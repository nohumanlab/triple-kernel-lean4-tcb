//! Stage 3 — Ephemeral `0700` scratch sandbox, portable Lean 4 discovery, `prlimit` & `killpg`.

use std::env;
use std::ffi::{OsStr, OsString};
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

use serde::{Deserialize, Serialize};

use crate::dlp::scan_dlp_markers;
use crate::error::VerifierError;
use crate::sha256::random_nonce_hex;

pub const DEFAULT_TOOLCHAIN_DIR: &str = "leanprover--lean4---v4.36.0";
pub const MAX_SUBPROCESS_OUTPUT_BYTES: u64 = 256 * 1024;
pub const MIN_RLIMIT_NOFILE: u64 = 64;
pub const MAX_RLIMIT_NOFILE: u64 = 4_096;
pub const MIN_TIMEOUT_MS: u64 = 250;
pub const MAX_TIMEOUT_MS: u64 = 120_000;
pub const DEFAULT_MAX_HEARTBEATS: u64 = 200_000;
pub const DEFAULT_MAX_REC_DEPTH: u32 = 1_000;
pub const DEFAULT_LEAN_MEM_MB: u32 = 1_024;
pub const DEFAULT_RLIMIT_AS_BYTES: u64 = 16 * 1024 * 1024 * 1024;
pub const DEFAULT_RLIMIT_FSIZE_BYTES: u64 = 64 * 1024 * 1024;
pub const DEFAULT_RLIMIT_NOFILE: u64 = 256;
pub const DEFAULT_TIMEOUT_MS: u64 = 20_000;
pub const SANDBOX_PREFLIGHT_EXIT_CODE: u8 = 78;

static GLOBAL_TOOLCHAIN_SERIALIZER: Mutex<()> = Mutex::new(());

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SandboxIsolation {
    #[default]
    Auto,
    Strict,
    RlimitOnly,
}

impl SandboxIsolation {
    #[must_use]
    pub fn mode_label(self) -> &'static str {
        match self {
            Self::Auto => {
                if cfg!(target_os = "linux") {
                    "landlock_auto"
                } else {
                    "rlimit_only"
                }
            }
            Self::Strict => "landlock_strict",
            Self::RlimitOnly => "rlimit_only",
        }
    }
}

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
    pub rlimit_nproc: Option<u64>,
    pub sandbox_isolation: SandboxIsolation,
    pub extra_ro_paths: Vec<PathBuf>,
    pub timeout_ms: u64,
}

impl SandboxPolicy {
    #[must_use]
    pub fn with_lean_bin(lean_bin: PathBuf) -> Self {
        Self {
            lean_bin,
            max_heartbeats: DEFAULT_MAX_HEARTBEATS,
            max_rec_depth: DEFAULT_MAX_REC_DEPTH,
            lean_mem_mb: DEFAULT_LEAN_MEM_MB,
            lean_threads: 1,
            serialize_workers: true,
            rlimit_as_bytes: DEFAULT_RLIMIT_AS_BYTES,
            rlimit_fsize_bytes: DEFAULT_RLIMIT_FSIZE_BYTES,
            rlimit_nofile: DEFAULT_RLIMIT_NOFILE,
            rlimit_nproc: None,
            sandbox_isolation: SandboxIsolation::Auto,
            extra_ro_paths: Vec::new(),
            timeout_ms: DEFAULT_TIMEOUT_MS,
        }
    }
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

#[cfg(target_os = "linux")]
fn resolve_trampoline_exe() -> Result<PathBuf, VerifierError> {
    if let Some(bin_env) = env::var_os("CARGO_BIN_EXE_triple-kernel-lean4-tcb") {
        let p = PathBuf::from(bin_env);
        if p.is_file() {
            return Ok(p);
        }
    }
    let exe = env::current_exe().map_err(|source| VerifierError::Io {
        path: PathBuf::from("<current_exe>"),
        source,
    })?;
    let parent_name = exe.parent().and_then(Path::file_name);
    let in_test_dir = parent_name == Some(OsStr::new("deps"))
        || (parent_name == Some(OsStr::new("out"))
            && exe
                .ancestors()
                .any(|a| a.file_name() == Some(OsStr::new("build"))));
    if in_test_dir {
        for ancestor in exe.ancestors().skip(1).take(6) {
            let bin = ancestor.join("triple-kernel-lean4-tcb");
            if bin.is_file() {
                return Ok(bin);
            }
        }
        return Err(VerifierError::PreflightFailed(
            "sandbox trampoline binary 'triple-kernel-lean4-tcb' not found in cargo target dir"
                .into(),
        ));
    }
    Ok(exe)
}

#[cfg(target_os = "linux")]
fn apply_landlock(
    rw_dirs: &[PathBuf],
    ro_paths: &[PathBuf],
    strict: bool,
) -> Result<(), VerifierError> {
    use landlock::{
        Access, AccessFs, AccessNet, CompatLevel, Compatible, PathBeneath, PathFd, Ruleset,
        RulesetAttr, RulesetCreatedAttr, RulesetStatus, ABI,
    };

    let (abi, compat) = if strict {
        (ABI::V4, CompatLevel::HardRequirement)
    } else {
        (ABI::V5, CompatLevel::BestEffort)
    };

    let mut ruleset = Ruleset::default()
        .set_compatibility(compat)
        .handle_access(AccessFs::from_all(abi))
        .map_err(|e| VerifierError::PreflightFailed(format!("LANDLOCK_FS_HANDLE: {e}").into()))?
        .handle_access(AccessNet::from_all(abi))
        .map_err(|e| VerifierError::PreflightFailed(format!("LANDLOCK_NET_HANDLE: {e}").into()))?
        .create()
        .map_err(|e| VerifierError::PreflightFailed(format!("LANDLOCK_CREATE: {e}").into()))?;

    let system_ro = [
        "/usr",
        "/bin",
        "/lib",
        "/lib64",
        "/etc/ld.so.cache",
        "/etc/ld.so.conf",
        "/etc/ld.so.conf.d",
        "/proc/self",
        "/sys/devices/system/cpu",
        "/dev/urandom",
        "/dev/zero",
    ];
    for p in system_ro.iter().map(Path::new) {
        let Ok(meta) = fs::metadata(p) else {
            continue;
        };
        let access = if meta.is_dir() {
            AccessFs::from_read(abi)
        } else {
            AccessFs::ReadFile.into()
        };
        let fd = PathFd::new(p).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_FD({}): {e}", p.display()).into())
        })?;
        ruleset = ruleset.add_rule(PathBeneath::new(fd, access)).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_RULE({}): {e}", p.display()).into())
        })?;
    }

    for p in ro_paths {
        let Ok(meta) = fs::metadata(p) else {
            if strict {
                return Err(VerifierError::PreflightFailed(
                    format!("LANDLOCK_RO_MISSING: {}", p.display()).into(),
                ));
            }
            continue;
        };
        let access = if meta.is_dir() {
            AccessFs::from_read(abi)
        } else {
            AccessFs::ReadFile | AccessFs::Execute
        };
        let fd = PathFd::new(p).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_FD({}): {e}", p.display()).into())
        })?;
        ruleset = ruleset.add_rule(PathBeneath::new(fd, access)).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_RULE({}): {e}", p.display()).into())
        })?;
    }

    for dir in rw_dirs {
        let fd = PathFd::new(dir).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RW_FD({}): {e}", dir.display()).into())
        })?;
        ruleset = ruleset
            .add_rule(PathBeneath::new(fd, AccessFs::from_all(abi)))
            .map_err(|e| {
                VerifierError::PreflightFailed(
                    format!("LANDLOCK_RW_RULE({}): {e}", dir.display()).into(),
                )
            })?;
    }

    if Path::new("/dev/null").exists() {
        let fd = PathFd::new("/dev/null").map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_DEVNULL_FD: {e}").into())
        })?;
        let devnull_access = AccessFs::ReadFile | AccessFs::WriteFile | AccessFs::Truncate;
        ruleset = ruleset
            .add_rule(PathBeneath::new(fd, devnull_access))
            .map_err(|e| {
                VerifierError::PreflightFailed(format!("LANDLOCK_DEVNULL_RULE: {e}").into())
            })?;
    }

    let status = ruleset.restrict_self().map_err(|e| {
        VerifierError::PreflightFailed(format!("LANDLOCK_RESTRICT_SELF: {e}").into())
    })?;
    if strict && status.ruleset != RulesetStatus::FullyEnforced {
        return Err(VerifierError::PreflightFailed(
            format!(
                "LANDLOCK_NOT_FULLY_ENFORCED: strict mode got {:?}",
                status.ruleset
            )
            .into(),
        ));
    }
    if !strict && status.ruleset == RulesetStatus::NotEnforced {
        eprintln!(
            "[sandbox] warning: Landlock Auto downgraded to {:?} (no_new_privs={})",
            status.ruleset, status.no_new_privs
        );
    }
    Ok(())
}

/// Hidden internal trampoline (`__sandbox-exec`) that enforces Landlock FS+Net isolation
/// before `exec()`ing `/usr/bin/prlimit ... -- <bin> <args...>`.
pub fn run_sandbox_trampoline(args: &[String]) -> Result<u8, VerifierError> {
    let mut rw_dirs: Vec<PathBuf> = Vec::new();
    let mut ro_paths: Vec<PathBuf> = Vec::new();
    let mut strict: Option<bool> = None;
    let mut split_idx: Option<usize> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--rw" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    VerifierError::InvalidConfig("missing path after --rw".into())
                })?;
                rw_dirs.push(PathBuf::from(val));
            }
            "--ro" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    VerifierError::InvalidConfig("missing path after --ro".into())
                })?;
                ro_paths.push(PathBuf::from(val));
            }
            "--mode" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    VerifierError::InvalidConfig("missing value after --mode".into())
                })?;
                strict = Some(match val.as_str() {
                    "strict" => true,
                    "auto" => false,
                    other => {
                        return Err(VerifierError::InvalidConfig(
                            format!("invalid __sandbox-exec --mode '{other}'").into(),
                        ));
                    }
                });
            }
            "--" => {
                split_idx = Some(i + 1);
                break;
            }
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in __sandbox-exec").into(),
                ));
            }
        }
        i += 1;
    }

    let strict_mode = strict.ok_or_else(|| {
        VerifierError::InvalidConfig("missing --mode in __sandbox-exec".into())
    })?;
    if rw_dirs.is_empty() {
        return Err(VerifierError::InvalidConfig(
            "missing --rw in __sandbox-exec".into(),
        ));
    }
    let cmd_start = split_idx.ok_or_else(|| {
        VerifierError::InvalidConfig("missing '--' separator in __sandbox-exec".into())
    })?;
    let cmd_slice = args.get(cmd_start..).filter(|s| !s.is_empty()).ok_or_else(|| {
        VerifierError::InvalidConfig("missing target command after '--' in __sandbox-exec".into())
    })?;

    #[cfg(target_os = "linux")]
    {
        if let Err(err) = apply_landlock(&rw_dirs, &ro_paths, strict_mode) {
            eprintln!("sandbox preflight failed: {err}");
            return Ok(SANDBOX_PREFLIGHT_EXIT_CODE);
        }
        let mut cmd = Command::new(&cmd_slice[0]);
        cmd.args(&cmd_slice[1..]);
        let err = cmd.exec();
        Err(VerifierError::Io {
            path: PathBuf::from(&cmd_slice[0]),
            source: err,
        })
    }

    #[cfg(not(target_os = "linux"))]
    {
        let _ = (rw_dirs, ro_paths, strict_mode, cmd_slice);
        Err(VerifierError::PreflightFailed(
            "__sandbox-exec requires Linux Landlock".into(),
        ))
    }
}

/// Runs `bin` inside Landlock (on Linux when `Auto`/`Strict`), `prlimit`, `env_clear()`,
/// isolated `PATH`/`HOME`/`LEAN_PATH`, bounded `256 KiB` pipe readers, and pre-reap `-pgid` `SIGKILL` watchdog.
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

    #[cfg(not(target_os = "linux"))]
    if policy.sandbox_isolation == SandboxIsolation::Strict {
        return Err(VerifierError::PreflightFailed(
            "SandboxIsolation::Strict requires Linux Landlock".into(),
        ));
    }

    let timeout_ms = policy.timeout_ms.clamp(MIN_TIMEOUT_MS, MAX_TIMEOUT_MS);
    let cpu_secs = (timeout_ms / 1000).max(2) + 5;
    let nofile = policy
        .rlimit_nofile
        .clamp(MIN_RLIMIT_NOFILE, MAX_RLIMIT_NOFILE);

    let build_prlimit_args = |target_bin: &Path| -> Vec<OsString> {
        let mut p_args: Vec<OsString> = vec![
            format!("--as={}", policy.rlimit_as_bytes).into(),
            format!("--fsize={}", policy.rlimit_fsize_bytes).into(),
            format!("--nofile={nofile}").into(),
            format!("--cpu={cpu_secs}").into(),
        ];
        if let Some(nproc) = policy.rlimit_nproc {
            p_args.push(format!("--nproc={nproc}").into());
        }
        p_args.push("--".into());
        p_args.push(target_bin.as_os_str().to_os_string());
        p_args
    };

    if scratch_dir.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(VerifierError::UnsafeFile {
            path: scratch_dir.to_path_buf(),
            reason: "parent-directory '..' traversal forbidden in scratch_dir".into(),
        });
    }
    // Default `rlimit_nproc` is `None` (caller opt-in) because Lean 4 / Lake worker threads
    // share the process user's RLIMIT_NPROC quota and a low static cap causes flaky pthread EAGAIN.
    let prlimit_bin = validate_executable_candidate(Path::new("/usr/bin/prlimit"))?;
    let prlimit_sha_pre =
        crate::sha256::sha256_file_safe(&prlimit_bin, crate::sha256::MAX_TOOLCHAIN_BIN_BYTES)?;
    let mut inner_args = build_prlimit_args(bin);
    inner_args.extend(args.iter().map(|s| s.as_ref().to_os_string()));

    let (mut cmd, trampoline_guard): (Command, Option<(PathBuf, Box<str>)>) = {
        #[cfg(target_os = "linux")]
        {
            let mode_opt = match policy.sandbox_isolation {
                SandboxIsolation::Auto => Some("auto"),
                SandboxIsolation::Strict => Some("strict"),
                SandboxIsolation::RlimitOnly => None,
            };
            if let Some(mode_str) = mode_opt {
                let trampoline = validate_executable_candidate(&resolve_trampoline_exe()?)?;
                let trampoline_sha = crate::sha256::sha256_file_safe(
                    &trampoline,
                    crate::sha256::MAX_TOOLCHAIN_BIN_BYTES,
                )?;
                let mut c = Command::new(&trampoline);
                c.arg("__sandbox-exec")
                    .arg("--rw")
                    .arg(scratch_dir);
                let toolchain_root_raw = policy
                    .lean_bin
                    .parent()
                    .and_then(Path::parent)
                    .filter(|p| p.is_dir())
                    .ok_or_else(|| {
                        VerifierError::PreflightFailed(
                            "LANDLOCK_TOOLCHAIN_ROOT_MISSING: toolchain root directory not found"
                                .into(),
                        )
                    })?;
                if toolchain_root_raw
                    .components()
                    .any(|c| matches!(c, Component::ParentDir))
                {
                    return Err(VerifierError::UnsafeFile {
                        path: toolchain_root_raw.to_path_buf(),
                        reason: "parent-directory '..' traversal forbidden in toolchain_root"
                            .into(),
                    });
                }
                let toolchain_root = fs::canonicalize(toolchain_root_raw).map_err(|source| {
                    VerifierError::Io {
                        path: toolchain_root_raw.to_path_buf(),
                        source,
                    }
                })?;
                c.arg("--ro").arg(&toolchain_root);
                for ro in &policy.extra_ro_paths {
                    if ro.components().any(|c| matches!(c, Component::ParentDir)) {
                        return Err(VerifierError::UnsafeFile {
                            path: ro.clone(),
                            reason: "parent-directory '..' traversal forbidden in extra_ro_paths"
                                .into(),
                        });
                    }
                    c.arg("--ro").arg(ro);
                }
                c.arg("--mode").arg(mode_str).arg("--").arg(&prlimit_bin);
                (c, Some((trampoline, trampoline_sha)))
            } else {
                (Command::new(&prlimit_bin), None)
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            (Command::new(&prlimit_bin), None)
        }
    };

    cmd.args(&inner_args)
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
    let prlimit_sha_post =
        crate::sha256::sha256_file_safe(&prlimit_bin, crate::sha256::MAX_TOOLCHAIN_BIN_BYTES)?;
    if prlimit_sha_pre != prlimit_sha_post {
        return Err(VerifierError::ImmutableViolation(
            "PRLIMIT_BINARY_DRIFT: /usr/bin/prlimit mutated during sandboxed execution".into(),
        ));
    }
    if let Some((trampoline_p, trampoline_sha_pre)) = trampoline_guard {
        let trampoline_sha_post = crate::sha256::sha256_file_safe(
            &trampoline_p,
            crate::sha256::MAX_TOOLCHAIN_BIN_BYTES,
        )?;
        if trampoline_sha_pre != trampoline_sha_post {
            return Err(VerifierError::ImmutableViolation(
                "TRAMPOLINE_BINARY_DRIFT: sandbox trampoline binary mutated during execution"
                    .into(),
            ));
        }
    }
    let exit_code = exit_status.and_then(|s| s.code());
    if policy.sandbox_isolation == SandboxIsolation::Strict
        && exit_code == Some(i32::from(SANDBOX_PREFLIGHT_EXIT_CODE))
    {
        return Err(VerifierError::PreflightFailed(stderr.trim().into()));
    }
    Ok(CmdResult {
        exit_code,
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
