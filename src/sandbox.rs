//! Stage 3 — Ephemeral `0700` scratch sandbox, portable Lean 4 discovery, `prlimit` & `killpg`.

use std::env;
use std::ffi::OsStr;
use std::fs::{self, DirBuilder, File};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

use crate::dlp::scan_dlp_markers;
use crate::error::VerifierError;
use crate::sha256::random_nonce_hex;

pub const DEFAULT_TOOLCHAIN_DIR: &str = "leanprover--lean4---v4.36.0";
pub const MAX_SUBPROCESS_OUTPUT_BYTES: u64 = 256 * 1024;
pub const MIN_RLIMIT_NOFILE: u64 = 64;
pub const MAX_RLIMIT_NOFILE: u64 = 4_096;
pub const MIN_TIMEOUT_MS: u64 = 250;
pub const MAX_TIMEOUT_MS: u64 = 120_000;

static GLOBAL_TOOLCHAIN_SERIALIZER: Mutex<()> = Mutex::new(());

#[derive(Debug, Clone)]
pub struct SandboxPolicy {
    pub lean_bin: PathBuf,
    pub max_heartbeats: u64,
    pub max_rec_depth: u32,
    pub lean_mem_mb: u32,
    pub lean_threads: u32,
    pub serialize_workers: bool,
    pub rlimit_as_bytes: u64,
    pub rlimit_fsize_bytes: u64,
    pub rlimit_nofile: u64,
    pub timeout_ms: u64,
}

/// Resolves the `lean` executable portably without hardcoded host usernames:
/// `--lean-bin` -> `LEAN_BIN` -> `$ELAN_HOME/toolchains/leanprover--lean4---v4.36.0/bin/lean`
/// -> `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean` -> `PATH`.
pub fn resolve_lean_binary(explicit: Option<&Path>) -> Result<PathBuf, VerifierError> {
    if let Some(p) = explicit {
        return validate_executable_candidate(p);
    }
    if let Ok(env_bin) = env::var("LEAN_BIN") {
        if !env_bin.trim().is_empty() {
            return validate_executable_candidate(Path::new(&env_bin));
        }
    }
    if let Ok(elan_home) = env::var("ELAN_HOME") {
        let p = PathBuf::from(elan_home)
            .join("toolchains")
            .join(DEFAULT_TOOLCHAIN_DIR)
            .join("bin")
            .join("lean");
        if p.is_file() {
            return validate_executable_candidate(&p);
        }
    }
    if let Ok(home) = env::var("HOME") {
        let p = PathBuf::from(home)
            .join(".elan")
            .join("toolchains")
            .join(DEFAULT_TOOLCHAIN_DIR)
            .join("bin")
            .join("lean");
        if p.is_file() {
            return validate_executable_candidate(&p);
        }
    }
    if let Ok(path_env) = env::var("PATH") {
        for dir in env::split_paths(&path_env) {
            let p = dir.join("lean");
            if p.is_file() {
                return validate_executable_candidate(&p);
            }
        }
    }
    Err(VerifierError::PreflightFailed(
        "Lean 4 binary not found; pass --lean-bin <path> or set LEAN_BIN / install via elan".into(),
    ))
}

fn validate_executable_candidate(path: &Path) -> Result<PathBuf, VerifierError> {
    if path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "parent-directory '..' traversal forbidden in binary path".into(),
        });
    }
    let canon = fs::canonicalize(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let meta = match fs::metadata(&canon) {
        Ok(meta) => meta,
        Err(source) => {
            return Err(VerifierError::Io {
                path: canon,
                source,
            });
        }
    };
    if !meta.file_type().is_file() {
        return Err(VerifierError::UnsafeFile {
            path: canon,
            reason: "resolved lean binary is not a regular file".into(),
        });
    }
    Ok(canon)
}

/// RAII guard for ephemeral `0700` scratch directory (`nhl-tcb-run-<nonce>`).
pub struct ScratchDirGuard {
    pub path: PathBuf,
}

fn verify_created_private_dir(path: &Path) -> Result<(), VerifierError> {
    let meta = fs::symlink_metadata(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "scratch path is symlink or non-directory".into(),
        });
    }
    #[cfg(unix)]
    if (meta.permissions().mode() & 0o077) != 0 {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "scratch directory mode wider than 0700".into(),
        });
    }
    Ok(())
}

impl ScratchDirGuard {
    pub fn create_secure() -> Result<Self, VerifierError> {
        let nonce = random_nonce_hex();
        let path = env::temp_dir().join(format!("nhl-tcb-run-{nonce}"));
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        {
            builder.mode(0o700);
        }
        if let Err(source) = builder.create(&path) {
            return Err(VerifierError::Io { path, source });
        }
        if let Err(err) = verify_created_private_dir(&path) {
            let _ = fs::remove_dir_all(&path);
            return Err(err);
        }
        let empty_home = path.join("empty_home");
        if let Err(source) = builder.create(&empty_home) {
            let _ = fs::remove_dir_all(&path);
            return Err(VerifierError::Io {
                path: empty_home,
                source,
            });
        }
        if let Err(err) = verify_created_private_dir(&empty_home) {
            let _ = fs::remove_dir_all(&path);
            return Err(err);
        }
        Ok(Self { path })
    }
}

impl Drop for ScratchDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Debug)]
pub struct CmdResult {
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
}

pub fn sanitize_diagnostics(raw: &str, scratch_dir: &Path, extra_markers: &[Box<str>]) -> Box<str> {
    let scratch_str = scratch_dir.display().to_string();
    let mut cleaned = raw.replace(&scratch_str, "<sandbox>");
    if cleaned.len() > 4096 {
        let mut end = 4096;
        while end > 0 && !cleaned.is_char_boundary(end) {
            end -= 1;
        }
        cleaned.truncate(end);
        cleaned.push_str("\n...[truncated]");
    }
    if scan_dlp_markers("diagnostics", &cleaned, extra_markers).is_err() {
        return "[REDACTED_BY_DLP_SCANNER]".into();
    }
    cleaned.trim().to_owned().into_boxed_str()
}

fn kill_process_group(pgid: u32) {
    #[cfg(unix)]
    {
        let neg_pgid = format!("-{pgid}");
        for kill_bin in ["/bin/kill", "/usr/bin/kill"] {
            if Path::new(kill_bin).exists() {
                let _ = Command::new(kill_bin)
                    .args(["-KILL", "--", &neg_pgid])
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .status();
                break;
            }
        }
    }
}

pub fn base_lean_flags(policy: &SandboxPolicy, scratch_dir: &Path, trust_zero: bool) -> Vec<String> {
    let mut args = Vec::with_capacity(12);
    if trust_zero {
        args.push("--trust=0".to_owned());
    }
    args.push("-j".to_owned());
    args.push(policy.lean_threads.max(1).to_string());
    args.push("-R".to_owned());
    args.push(scratch_dir.display().to_string());
    args.push("-M".to_owned());
    args.push(policy.lean_mem_mb.to_string());
    args.push("-D".to_owned());
    args.push(format!("maxHeartbeats={}", policy.max_heartbeats));
    args.push("-D".to_owned());
    args.push(format!("maxRecDepth={}", policy.max_rec_depth));
    args
}

/// Runs `bin` inside `prlimit`, `env_clear()`, isolated `PATH`/`HOME`/`LEAN_PATH`,
/// bounded `256 KiB` pipe readers, and pre-reap `-pgid` `SIGKILL` watchdog.
pub fn run_sandboxed_bin<S: AsRef<OsStr>>(
    bin: &Path,
    args: &[S],
    env_path_dir: &Path,
    scratch_dir: &Path,
    policy: &SandboxPolicy,
    stdout_file: Option<File>,
) -> Result<CmdResult, VerifierError> {
    let _worker_guard = if policy.serialize_workers {
        Some(
            GLOBAL_TOOLCHAIN_SERIALIZER
                .lock()
                .unwrap_or_else(|e| e.into_inner()),
        )
    } else {
        None
    };

    let prlimit_path = Path::new("/usr/bin/prlimit");
    #[cfg(target_os = "linux")]
    if !prlimit_path.exists() {
        return Err(VerifierError::PreflightFailed(
            "required '/usr/bin/prlimit' binary missing on Linux host".into(),
        ));
    }

    let timeout_ms = policy.timeout_ms.clamp(MIN_TIMEOUT_MS, MAX_TIMEOUT_MS);
    let cpu_secs = (timeout_ms / 1000).max(2) + 5;
    let nofile = policy
        .rlimit_nofile
        .clamp(MIN_RLIMIT_NOFILE, MAX_RLIMIT_NOFILE);
    let mut cmd = if prlimit_path.exists() {
        let mut c = Command::new(prlimit_path);
        c.arg(format!("--as={}", policy.rlimit_as_bytes))
            .arg(format!("--fsize={}", policy.rlimit_fsize_bytes))
            .arg(format!("--nofile={nofile}"))
            .arg(format!("--cpu={cpu_secs}"))
            .arg("--")
            .arg(bin);
        c
    } else {
        Command::new(bin)
    };

    cmd.args(args)
        .current_dir(scratch_dir)
        .env_clear()
        .env("PATH", env_path_dir)
        .env("HOME", scratch_dir.join("empty_home"))
        .env("LEAN_PATH", scratch_dir)
        .env("LEAN_ABORT_ON_PANIC", "1")
        .stdin(Stdio::null())
        .stderr(Stdio::piped());

    match stdout_file {
        Some(f) => {
            cmd.stdout(Stdio::from(f));
        }
        None => {
            cmd.stdout(Stdio::piped());
        }
    }

    #[cfg(unix)]
    {
        cmd.process_group(0);
    }

    let mut child = cmd.spawn().map_err(|source| VerifierError::Io {
        path: bin.to_path_buf(),
        source,
    })?;
    let pgid = child.id();
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(p) = stdout_pipe {
            let _ = p.take(MAX_SUBPROCESS_OUTPUT_BYTES).read_to_end(&mut buf);
        }
        String::from_utf8_lossy(&buf).into_owned()
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(p) = stderr_pipe {
            let _ = p.take(MAX_SUBPROCESS_OUTPUT_BYTES).read_to_end(&mut buf);
        }
        String::from_utf8_lossy(&buf).into_owned()
    });

    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut timed_out = false;
    let exit_status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    kill_process_group(pgid);
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(_) => {
                kill_process_group(pgid);
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok(CmdResult {
        exit_code: exit_status.and_then(|s| s.code()),
        timed_out,
        stdout,
        stderr,
    })
}

pub fn run_sandboxed_lean(
    policy: &SandboxPolicy,
    scratch_dir: &Path,
    lean_args: &[String],
) -> Result<CmdResult, VerifierError> {
    let bin_dir = policy
        .lean_bin
        .parent()
        .unwrap_or_else(|| Path::new("/nonexistent"));
    run_sandboxed_bin(&policy.lean_bin, lean_args, bin_dir, scratch_dir, policy, None)
}
