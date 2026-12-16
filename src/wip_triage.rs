//! Deterministic `git status --porcelain=v1` WIP Triage Gate (`cswrld.brick_triage_plan.v1`).
//!
//! Classifies dirty repository entries into 5 deterministic buckets without touching or mutating
//! any source repository files, enforcing `expand_blocked = total_dirty > 0` and `auto_deploy = false`.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use crate::dlp::scan_dlp_markers;
use crate::error::VerifierError;
use crate::sha256::{read_utf8_safe, sha256_hex, write_bytes_atomic_safe};

pub const TRIAGE_SCHEMA_ID: &str = "cswrld.brick_triage_plan.v1";
pub const MAX_PORCELAIN_BYTES: u64 = 16 * 1024 * 1024;
pub const TOP_DIRECTORY_LIMIT: usize = 20;
pub const TRIAGE_FILE_MODE: u32 = 0o644;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TriageBucket {
    PromoteBrickCandidate,
    SealEvidence0444,
    ReviewCorePatch,
    PurgeTransientNoise,
    UnclassifiedHold,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BucketCounts {
    pub promote_brick_candidate: usize,
    pub seal_evidence_0444: usize,
    pub review_core_patch: usize,
    pub purge_transient_noise: usize,
    pub unclassified_hold: usize,
}

impl BucketCounts {
    fn record(&mut self, bucket: TriageBucket) {
        match bucket {
            TriageBucket::PromoteBrickCandidate => self.promote_brick_candidate += 1,
            TriageBucket::SealEvidence0444 => self.seal_evidence_0444 += 1,
            TriageBucket::ReviewCorePatch => self.review_core_patch += 1,
            TriageBucket::PurgeTransientNoise => self.purge_transient_noise += 1,
            TriageBucket::UnclassifiedHold => self.unclassified_hold += 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectoryBreakdownEntry {
    pub directory: Box<str>,
    pub count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TriagedEntry {
    pub status_xy: Box<str>,
    pub path: Box<str>,
    pub bucket: TriageBucket,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BrickTriagePlan {
    pub schema: Box<str>,
    pub auto_deploy: bool,
    pub repo_label: Box<str>,
    pub porcelain_sha256: Box<str>,
    pub total_dirty: usize,
    pub expand_blocked: bool,
    pub bucket_counts: BucketCounts,
    pub top_directories: Vec<DirectoryBreakdownEntry>,
    pub entries: Vec<TriagedEntry>,
    pub plan_sha256: Box<str>,
}

#[derive(Debug, Clone)]
pub struct TriageWipRequest {
    pub porcelain_path: PathBuf,
    pub repo_label: Option<Box<str>>,
    /// Destination path written atomically via `write_bytes_atomic_safe` (`O_NOFOLLOW` temp + `fsync` + `rename`).
    pub out_path: PathBuf,
    pub extra_forbidden_markers: Vec<Box<str>>,
    pub extra_core_prefixes: Vec<Box<str>>,
}

#[derive(Serialize)]
struct PlanHashView<'a> {
    schema: &'a str,
    auto_deploy: bool,
    repo_label: &'a str,
    porcelain_sha256: &'a str,
    total_dirty: usize,
    expand_blocked: bool,
    bucket_counts: &'a BucketCounts,
    top_directories: &'a [DirectoryBreakdownEntry],
    entries: &'a [TriagedEntry],
    plan_sha256: &'a str,
}

/// Computes the deterministic SHA-256 over `plan` with `plan_sha256` cleared.
pub fn compute_plan_sha256(plan: &BrickTriagePlan) -> Result<Box<str>, VerifierError> {
    let view = PlanHashView {
        schema: &plan.schema,
        auto_deploy: plan.auto_deploy,
        repo_label: &plan.repo_label,
        porcelain_sha256: &plan.porcelain_sha256,
        total_dirty: plan.total_dirty,
        expand_blocked: plan.expand_blocked,
        bucket_counts: &plan.bucket_counts,
        top_directories: &plan.top_directories,
        entries: &plan.entries,
        plan_sha256: "",
    };
    let canonical = serde_json::to_vec(&view)?;
    Ok(sha256_hex(&canonical))
}

fn unquote_git_path(raw: &str) -> String {
    if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        let inner = &raw[1..raw.len() - 1];
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch == '\\' {
                match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('t') => out.push('\t'),
                    Some('r') => out.push('\r'),
                    Some('"') => out.push('"'),
                    Some('\\') => out.push('\\'),
                    Some(other) => {
                        out.push('\\');
                        out.push(other);
                    }
                    None => out.push('\\'),
                }
            } else {
                out.push(ch);
            }
        }
        out
    } else {
        raw.to_owned()
    }
}

/// Parses a single non-empty `git status --porcelain=v1` (`XY PATH`) line fail-closed.
pub fn parse_porcelain_line(raw_line: &str) -> Result<(Box<str>, Box<str>), VerifierError> {
    let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
    let bytes = line.as_bytes();
    if bytes.len() < 4 || bytes[2] != b' ' {
        return Err(VerifierError::PreflightFailed(
            "PORCELAIN_MALFORMED_LINE: expected 'XY PATH' porcelain=v1 format".into(),
        ));
    }
    let status_xy = &line[..2];
    let mut path_part = &line[3..];
    let is_rename_or_copy =
        matches!(bytes[0], b'R' | b'C') || matches!(bytes[1], b'R' | b'C');
    if is_rename_or_copy {
        if let Some((_, dest)) = path_part.rsplit_once(" -> ") {
            path_part = dest;
        }
    }
    let unquoted = unquote_git_path(path_part);
    if unquoted.trim().is_empty() {
        return Err(VerifierError::PreflightFailed(
            "PORCELAIN_EMPTY_PATH: entry path cannot be empty".into(),
        ));
    }
    Ok((status_xy.into(), unquoted.into_boxed_str()))
}

fn lower_extension(file_name_lower: &str) -> Option<&str> {
    let dot = file_name_lower.rfind('.')?;
    if dot == 0 || dot + 1 >= file_name_lower.len() {
        return None;
    }
    Some(&file_name_lower[dot + 1..])
}

fn normalize_core_prefix(raw: &str) -> Cow<'_, str> {
    let trimmed = raw.trim();
    if !trimmed.contains('\\') && !trimmed.bytes().any(|b| b.is_ascii_uppercase()) {
        let stripped = trimmed.strip_prefix("./").unwrap_or(trimmed).trim_matches('/');
        return Cow::Borrowed(stripped);
    }
    let norm = trimmed.replace('\\', "/");
    let stripped = norm.strip_prefix("./").unwrap_or(&norm);
    Cow::Owned(stripped.trim_matches('/').to_ascii_lowercase())
}

/// Zero-allocation exact-segment-boundary check for root-anchored `--core-prefix` rules.
fn is_root_dir_prefix(lower_path: &str, prefix_lower: &str) -> bool {
    !prefix_lower.is_empty()
        && lower_path
            .strip_prefix(prefix_lower)
            .is_some_and(|after| after.is_empty() || after.starts_with('/'))
}

/// Zero-allocation exact-segment-boundary check for generic core directories (`scripts/ci`, `.github`).
fn has_dir_subpath(lower_path: &str, subpath_lower: &str) -> bool {
    if subpath_lower.is_empty() {
        return false;
    }
    let mut rest = lower_path;
    loop {
        if rest
            .strip_prefix(subpath_lower)
            .is_some_and(|after| after.is_empty() || after.starts_with('/'))
        {
            return true;
        }
        let Some(slash_idx) = rest.find('/') else {
            return false;
        };
        rest = &rest[slash_idx + 1..];
    }
}

/// Deterministically classifies a repository-relative path into a `TriageBucket`.
#[must_use]
pub fn classify_wip_path(path: &str) -> TriageBucket {
    classify_wip_path_normalized(path, &[])
}

/// Deterministically classifies a repository-relative path into a `TriageBucket`,
/// treating `extra_core_prefixes` (in addition to `scripts/ci` and `.github`) as core patches.
#[must_use]
pub fn classify_wip_path_with_prefixes(
    path: &str,
    extra_core_prefixes: &[Box<str>],
) -> TriageBucket {
    let normalized: Vec<Cow<'_, str>> = extra_core_prefixes
        .iter()
        .map(|p| normalize_core_prefix(p))
        .filter(|p| !p.is_empty())
        .collect();
    classify_wip_path_normalized(path, &normalized)
}

fn classify_wip_path_normalized(path: &str, normalized_prefixes: &[Cow<'_, str>]) -> TriageBucket {
    let norm = path.replace('\\', "/");
    let stripped = norm.strip_prefix("./").unwrap_or(&norm);
    let is_dir = stripped.ends_with('/');
    let trimmed = stripped.trim_end_matches('/');
    let lower = trimmed.to_ascii_lowercase();
    let file_name = lower.rsplit('/').next().unwrap_or(&lower);
    let ext = if is_dir {
        None
    } else {
        lower_extension(file_name)
    };

    if lower
        .split('/')
        .any(|seg| seg == "__pycache__" || seg == ".ds_store")
        || (!is_dir
            && (matches!(ext, Some("pyc" | "log" | "tmp" | "bak"))
                || lower.ends_with('~')
                || file_name.contains(".bak-")
                || file_name.contains(".bak.")
                || file_name.contains(".tmp-")))
    {
        return TriageBucket::PurgeTransientNoise;
    }

    if matches!(
        ext,
        Some("cu" | "cuh" | "ptx" | "cubin" | "rs" | "lean" | "triton")
    ) {
        return TriageBucket::PromoteBrickCandidate;
    }

    if lower.contains(".session/evidence")
        || lower.contains("receipt")
        || lower.contains("bench")
        || lower.contains("eval")
        || matches!(ext, Some("json" | "jsonl" | "csv"))
    {
        return TriageBucket::SealEvidence0444;
    }

    let is_core_dir = has_dir_subpath(&lower, "scripts/ci")
        || has_dir_subpath(&lower, ".github")
        || normalized_prefixes
            .iter()
            .any(|p| is_root_dir_prefix(&lower, p));
    if is_core_dir || matches!(ext, Some("py" | "sh" | "toml" | "md")) {
        return TriageBucket::ReviewCorePatch;
    }

    TriageBucket::UnclassifiedHold
}

fn directory_bucket_key(path: &str) -> Box<str> {
    let norm = path.replace('\\', "/");
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm).trim_end_matches('/');
    let mut segs = trimmed.split('/').filter(|s| !s.is_empty());
    let Some(first) = segs.next() else {
        return ".".into();
    };
    let Some(second) = segs.next() else {
        return ".".into();
    };
    if segs.next().is_some() {
        format!("{first}/{second}").into_boxed_str()
    } else {
        first.into()
    }
}

/// Parses a `git status --porcelain=v1` file, classifies every dirty path, and atomically writes
/// a sealed `cswrld.brick_triage_plan.v1` JSON plan.
pub fn triage_wip(req: &TriageWipRequest) -> Result<BrickTriagePlan, VerifierError> {
    let repo_label: Box<str> = match &req.repo_label {
        Some(raw) => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err(VerifierError::InvalidConfig(
                    "empty --repo-label is forbidden".into(),
                ));
            }
            if let Err(dlp_err) =
                scan_dlp_markers("repo_label", trimmed, &req.extra_forbidden_markers)
            {
                return Err(VerifierError::PreflightFailed(dlp_err));
            }
            trimmed.into()
        }
        None => "unspecified".into(),
    };

    let mut normalized_prefixes = Vec::with_capacity(req.extra_core_prefixes.len());
    for prefix in &req.extra_core_prefixes {
        let norm_p = normalize_core_prefix(prefix);
        if norm_p.is_empty() {
            return Err(VerifierError::InvalidConfig(
                "empty --core-prefix is forbidden".into(),
            ));
        }
        if let Err(dlp_err) =
            scan_dlp_markers("core_prefix", prefix.trim(), &req.extra_forbidden_markers)
        {
            return Err(VerifierError::PreflightFailed(dlp_err));
        }
        normalized_prefixes.push(norm_p);
    }

    let raw = read_utf8_safe(&req.porcelain_path, MAX_PORCELAIN_BYTES)?;
    if let Err(dlp_err) = scan_dlp_markers("porcelain", &raw, &req.extra_forbidden_markers) {
        return Err(VerifierError::PreflightFailed(dlp_err));
    }
    let porcelain_sha256 = sha256_hex(raw.as_bytes());

    let mut entries = Vec::new();
    let mut bucket_counts = BucketCounts::default();
    let mut dir_counts: BTreeMap<Box<str>, usize> = BTreeMap::new();

    for line in raw.split('\n') {
        if line.is_empty() || line == "\r" {
            continue;
        }
        let (status_xy, path) = parse_porcelain_line(line)?;
        let bucket = classify_wip_path_normalized(&path, &normalized_prefixes);
        bucket_counts.record(bucket);
        let dir_key = directory_bucket_key(&path);
        *dir_counts.entry(dir_key).or_insert(0) += 1;
        entries.push(TriagedEntry {
            status_xy,
            path,
            bucket,
        });
    }

    entries.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.status_xy.cmp(&b.status_xy))
    });

    let mut top_directories: Vec<DirectoryBreakdownEntry> = dir_counts
        .into_iter()
        .map(|(directory, count)| DirectoryBreakdownEntry { directory, count })
        .collect();
    top_directories.sort_by(|a, b| {
        b.count
            .cmp(&a.count)
            .then_with(|| a.directory.cmp(&b.directory))
    });
    top_directories.truncate(TOP_DIRECTORY_LIMIT);

    let total_dirty = entries.len();
    let mut plan = BrickTriagePlan {
        schema: TRIAGE_SCHEMA_ID.into(),
        auto_deploy: false,
        repo_label,
        porcelain_sha256,
        total_dirty,
        expand_blocked: total_dirty > 0,
        bucket_counts,
        top_directories,
        entries,
        plan_sha256: "".into(),
    };
    plan.plan_sha256 = compute_plan_sha256(&plan)?;

    let mut json = serde_json::to_string_pretty(&plan)?;
    json.push('\n');
    write_bytes_atomic_safe(&req.out_path, json.as_bytes(), TRIAGE_FILE_MODE)?;
    Ok(plan)
}
