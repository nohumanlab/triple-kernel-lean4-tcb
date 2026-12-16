//! Path-safety, symlink/canonicalization boundary guards, and Unix executable verification.

use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::ErrorKind;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};

use crate::error::VerifierError;
#[cfg(unix)]
use crate::sha256::UNIX_SAFE_OPEN_FLAGS;

fn verify_unix_exec_metadata(
    path: &Path,
    meta: &fs::Metadata,
    require_root: bool,
) -> Result<(), VerifierError> {
    if !meta.file_type().is_file() {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "resolved executable is not a regular file".into(),
        });
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode();
        let forbidden_write_mask = if require_root { 0o022 } else { 0o002 };
        if (mode & forbidden_write_mask) != 0 {
            return Err(VerifierError::UnsafeFile {
                path: path.to_path_buf(),
                reason: if require_root {
                    "system executable is group/world-writable".into()
                } else {
                    "executable is world-writable".into()
                },
            });
        }
        if (mode & 0o111) == 0 {
            return Err(VerifierError::UnsafeFile {
                path: path.to_path_buf(),
                reason: "executable lacks execute permission bit".into(),
            });
        }
        if (mode & 0o6000) != 0 {
            return Err(VerifierError::UnsafeFile {
                path: path.to_path_buf(),
                reason: "setuid/setgid executable forbidden".into(),
            });
        }
        if require_root && meta.uid() != 0 {
            return Err(VerifierError::UnsafeFile {
                path: path.to_path_buf(),
                reason: "system executable is not root-owned (uid != 0)".into(),
            });
        }
    }
    #[cfg(not(unix))]
    let _ = require_root;
    Ok(())
}

fn open_verified_exec_fd(
    canon: &Path,
    lmeta: &fs::Metadata,
    require_root: bool,
) -> Result<File, VerifierError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(UNIX_SAFE_OPEN_FLAGS);
    }
    let file = opts.open(canon).map_err(|source| VerifierError::Io {
        path: canon.to_path_buf(),
        source,
    })?;
    let fd_meta = file.metadata().map_err(|source| VerifierError::Io {
        path: canon.to_path_buf(),
        source,
    })?;
    #[cfg(unix)]
    if (lmeta.dev(), lmeta.ino()) != (fd_meta.dev(), fd_meta.ino()) {
        return Err(VerifierError::UnsafeFile {
            path: canon.to_path_buf(),
            reason: "executable dev/ino shifted between stat and O_NOFOLLOW open".into(),
        });
    }
    #[cfg(not(unix))]
    let _ = lmeta;
    verify_unix_exec_metadata(canon, &fd_meta, require_root)?;
    Ok(file)
}

pub(crate) fn validate_executable_candidate(path: &Path) -> Result<PathBuf, VerifierError> {
    if path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "parent-directory '..' traversal forbidden in binary path".into(),
        });
    }
    let lmeta = fs::symlink_metadata(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if lmeta.file_type().is_symlink() {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "symlink forbidden at executable path".into(),
        });
    }
    let canon = fs::canonicalize(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let _file = open_verified_exec_fd(&canon, &lmeta, false)?;
    Ok(canon)
}

/// Validates and opens a root-owned system executable with `O_NOFOLLOW`, verifying `(dev, ino)`
/// parity and Unix metadata on the open file descriptor to bind the handle before execution.
pub fn open_verified_system_root_executable(path: &Path) -> Result<(PathBuf, File), VerifierError> {
    if !path.is_absolute() {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "system executable path must be absolute".into(),
        });
    }
    if path
        .components()
        .any(|c| matches!(c, Component::CurDir | Component::ParentDir))
    {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "'.' and '..' components forbidden in system executable path".into(),
        });
    }
    walk_no_symlink_components(path, "system executable path", false)?;
    let lmeta = fs::symlink_metadata(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let canon = fs::canonicalize(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if canon != path {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "system executable path diverges from canonical path".into(),
        });
    }
    let file = open_verified_exec_fd(&canon, &lmeta, true)?;
    Ok((canon, file))
}

/// Validates a root-owned system executable (such as `/usr/bin/prlimit`) strictly without symlinks
/// along any ancestor or leaf component, confirming canonical path parity and non-writable Unix mode.
pub fn validate_system_root_executable(path: &Path) -> Result<PathBuf, VerifierError> {
    let (canon, _file) = open_verified_system_root_executable(path)?;
    Ok(canon)
}

fn lexical_abs_path(path: &Path) -> Result<PathBuf, VerifierError> {
    let mut out = if path.is_absolute() {
        PathBuf::new()
    } else {
        env::current_dir().map_err(|source| VerifierError::Io {
            path: path.to_path_buf(),
            source,
        })?
    };
    for comp in path.components() {
        match comp {
            Component::RootDir => out.push("/"),
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(VerifierError::UnsafeFile {
                    path: path.to_path_buf(),
                    reason: "parent-directory '..' traversal forbidden".into(),
                });
            }
            Component::Normal(seg) => out.push(seg),
        }
    }
    Ok(out)
}

fn walk_no_symlink_components(
    path: &Path,
    label: &str,
    allow_missing: bool,
) -> Result<bool, VerifierError> {
    let mut walk = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::RootDir => walk.push("/"),
            Component::Prefix(p) => walk.push(p.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(VerifierError::UnsafeFile {
                    path: path.to_path_buf(),
                    reason: format!("parent-directory '..' traversal forbidden in {label}").into(),
                });
            }
            Component::Normal(seg) => {
                walk.push(seg);
                match fs::symlink_metadata(&walk) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() {
                            return Err(VerifierError::UnsafeFile {
                                path: walk,
                                reason: format!("symlink forbidden in {label} or ancestor").into(),
                            });
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::NotFound && allow_missing => {
                        return Ok(false);
                    }
                    Err(source) => {
                        return Err(VerifierError::Io { path: walk, source });
                    }
                }
            }
        }
    }
    Ok(true)
}

fn canonicalize_checked(path: &Path, label: &str) -> Result<PathBuf, VerifierError> {
    let canon = fs::canonicalize(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let expected = lexical_abs_path(path)?;
    if canon != expected {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: format!("{label} canonical path diverges from lexical path (symlink escape)")
                .into(),
        });
    }
    Ok(canon)
}

/// Rejects `..` and symlinks along all components of `dir`, verifying canonical boundary parity.
pub fn validate_no_symlink_dir(dir: &Path, label: &str) -> Result<PathBuf, VerifierError> {
    walk_no_symlink_components(dir, label, false)?;
    let leaf_meta = fs::symlink_metadata(dir).map_err(|source| VerifierError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    if leaf_meta.file_type().is_symlink() || !leaf_meta.file_type().is_dir() {
        return Err(VerifierError::UnsafeFile {
            path: dir.to_path_buf(),
            reason: format!("{label} is symlink or non-directory").into(),
        });
    }
    canonicalize_checked(dir, label)
}

/// Rejects `..` and symlinks along all existing components of an `extra_ro_paths` entry.
/// Returns `Ok(None)` when missing and `allow_missing` is true so `Strict` Landlock fails closed
/// with `LANDLOCK_RO_MISSING`; broken symlinks are always rejected via `symlink_metadata`.
pub fn validate_no_symlink_ro_path(
    ro_path: &Path,
    allow_missing: bool,
) -> Result<Option<PathBuf>, VerifierError> {
    if !walk_no_symlink_components(ro_path, "extra_ro_paths", allow_missing)? {
        return Ok(None);
    }
    canonicalize_checked(ro_path, "extra_ro_paths").map(Some)
}
