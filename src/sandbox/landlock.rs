//! Linux Landlock LSM ruleset enforcement and `__sandbox-exec` trampoline.

#[cfg(target_os = "linux")]
use std::env;
#[cfg(target_os = "linux")]
use std::ffi::OsStr;
#[cfg(target_os = "linux")]
use std::fs::{self, OpenOptions};
#[cfg(target_os = "linux")]
use std::io::ErrorKind;
#[cfg(target_os = "linux")]
use std::os::unix::fs::OpenOptionsExt;
#[cfg(target_os = "linux")]
use std::os::unix::io::AsRawFd;
#[cfg(target_os = "linux")]
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
#[cfg(target_os = "linux")]
use std::process::Command;

use crate::error::VerifierError;
#[cfg(target_os = "linux")]
use super::{open_verified_system_root_executable, SANDBOX_PREFLIGHT_EXIT_CODE};

#[cfg(target_os = "linux")]
pub(crate) fn resolve_trampoline_exe() -> Result<PathBuf, VerifierError> {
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

    let mut nofollow_opts = OpenOptions::new();
    nofollow_opts
        .read(true)
        .custom_flags(libc::O_PATH | libc::O_NOFOLLOW | libc::O_CLOEXEC);

    for p in ro_paths {
        let fd = match nofollow_opts.open(p) {
            Ok(fd) => fd,
            Err(e) if e.kind() == ErrorKind::NotFound => {
                if strict {
                    return Err(VerifierError::PreflightFailed(
                        format!("LANDLOCK_RO_MISSING: {}", p.display()).into(),
                    ));
                }
                continue;
            }
            Err(e) if e.raw_os_error() == Some(libc::ELOOP) => {
                return Err(VerifierError::PreflightFailed(
                    format!("LANDLOCK_RO_SYMLINK_FORBIDDEN: {}", p.display()).into(),
                ));
            }
            Err(e) => {
                return Err(VerifierError::PreflightFailed(
                    format!("LANDLOCK_RO_FD({}): {e}", p.display()).into(),
                ));
            }
        };
        let fmeta = fd.metadata().map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_STAT({}): {e}", p.display()).into())
        })?;
        if fmeta.file_type().is_symlink() {
            return Err(VerifierError::PreflightFailed(
                format!("LANDLOCK_RO_SYMLINK_FORBIDDEN: {}", p.display()).into(),
            ));
        }
        let access = if fmeta.is_dir() {
            AccessFs::from_read(abi)
        } else {
            AccessFs::ReadFile | AccessFs::Execute
        };
        ruleset = ruleset.add_rule(PathBeneath::new(fd, access)).map_err(|e| {
            VerifierError::PreflightFailed(format!("LANDLOCK_RO_RULE({}): {e}", p.display()).into())
        })?;
    }

    for dir in rw_dirs {
        let fd = nofollow_opts.open(dir).map_err(|e| {
            if e.raw_os_error() == Some(libc::ELOOP) {
                VerifierError::PreflightFailed(
                    format!("LANDLOCK_RW_SYMLINK_FORBIDDEN: {}", dir.display()).into(),
                )
            } else {
                VerifierError::PreflightFailed(
                    format!("LANDLOCK_RW_FD({}): {e}", dir.display()).into(),
                )
            }
        })?;
        let fmeta = fd.metadata().map_err(|e| {
            VerifierError::PreflightFailed(
                format!("LANDLOCK_RW_STAT({}): {e}", dir.display()).into(),
            )
        })?;
        if fmeta.file_type().is_symlink() || !fmeta.is_dir() {
            return Err(VerifierError::PreflightFailed(
                format!("LANDLOCK_RW_SYMLINK_FORBIDDEN: {}", dir.display()).into(),
            ));
        }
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
    let mut expected_prlimit_sha: Option<String> = None;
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
            "--prlimit-sha256" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    VerifierError::InvalidConfig("missing digest after --prlimit-sha256".into())
                })?;
                expected_prlimit_sha = Some(val.clone());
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
        let (prlimit_checked, mut prlimit_file) =
            match open_verified_system_root_executable(Path::new(&cmd_slice[0])) {
                Ok(pair) => pair,
                Err(err) => {
                    eprintln!("sandbox preflight failed: {err}");
                    return Ok(SANDBOX_PREFLIGHT_EXIT_CODE);
                }
            };
        if let Some(expected_sha) = expected_prlimit_sha {
            let actual_sha = match crate::sha256::sha256_opened_file(
                &mut prlimit_file,
                &prlimit_checked,
                crate::sha256::MAX_TOOLCHAIN_BIN_BYTES,
            ) {
                Ok(s) => s,
                Err(err) => {
                    eprintln!("sandbox preflight failed: {err}");
                    return Ok(SANDBOX_PREFLIGHT_EXIT_CODE);
                }
            };
            if actual_sha.as_ref() != expected_sha {
                eprintln!("sandbox preflight failed: PRLIMIT_TRAMPOLINE_SHA_MISMATCH");
                return Ok(SANDBOX_PREFLIGHT_EXIT_CODE);
            }
        }
        // NOTE (`#![forbid(unsafe_code)]`): `fexecve(2)` / `execveat(2)` on an open fd requires
        // `unsafe` FFI and is barred by crate policy. Binding the `O_NOFOLLOW`-opened,
        // SHA-256-verified fd via `/proc/self/fd/<fd>` with `.arg0(&prlimit_checked)` ensures
        // the kernel opens the pinned inode directly without a path-based TOCTOU race.
        let proc_fd_path = format!("/proc/self/fd/{}", prlimit_file.as_raw_fd());
        let mut cmd = Command::new(&proc_fd_path);
        cmd.arg0(&prlimit_checked);
        cmd.args(&cmd_slice[1..]);
        let err = cmd.exec();
        Err(VerifierError::Io {
            path: prlimit_checked,
            source: err,
        })
    }

    #[cfg(not(target_os = "linux"))]
    {
        let _ = (rw_dirs, ro_paths, expected_prlimit_sha, strict_mode, cmd_slice);
        Err(VerifierError::PreflightFailed(
            "__sandbox-exec requires Linux Landlock".into(),
        ))
    }
}
