use std::path::PathBuf;
use thiserror::Error;

/// Structured fail-closed error type for the verification harness.
#[derive(Debug, Error)]
pub enum VerifierError {
    #[error("I/O error at '{path}': {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("Unsafe path or file rejected at '{path}': {reason}")]
    UnsafeFile { path: PathBuf, reason: Box<str> },

    #[error("JSON serialization error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("Immutable plane integrity violation: {0}")]
    ImmutableViolation(Box<str>),

    #[error("Preflight check failed: {0}")]
    PreflightFailed(Box<str>),

    #[error("Invalid CLI or configuration: {0}")]
    InvalidConfig(Box<str>),
}
