//! Streaming `lean4export` NDJSON type/safety audit and bounded Lean diagnostic extraction.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use serde_json::Value;

use crate::error::VerifierError;
use crate::harness::{AxiomProfile, EXPECTED_TARGET_TYPE_CONST};
use crate::sandbox::sanitize_diagnostics;

pub const MIN_EXPORT_BYTES: u64 = 1_024;
/// Minimum declaration floors per external kernel checker:
/// minimal pure-`Prop` proofs (`pub_01`) export 5 declarations in `con-ron`/`con-leche`
/// (`False`, `Not`, `Spec.TargetStatement`, `CandidateProof.solution`, `_nhl_checked_*`)
/// and 6 in `nanoda_bin`; anything below the per-kernel floor fails closed as `Error`.
pub const MIN_CONRON_ACCEPTED_DECLS: u64 = 5;
pub const MIN_NANODA_CHECKED_DECLS: u64 = 6;
pub const MIN_CONLECHE_ACCEPTED_DECLS: u64 = 5;
pub const MIN_ACCEPTED_DECLS: u64 = MIN_CONRON_ACCEPTED_DECLS;
pub const MAX_NAME_CHAIN_DEPTH: u16 = 64;
pub const MIN_NAME_HEAP_BYTES: usize = 64;
pub const MAX_NAME_HEAP_BYTES: usize = 256 * 1024 * 1024;
pub const DEFAULT_MAX_NAME_HEAP_BYTES: usize = 64 * 1024 * 1024;
pub const MIN_NDJSON_LINE_BYTES: usize = 64;
pub const MAX_NDJSON_LINE_BYTES: usize = 1024 * 1024;
pub const MIN_NDJSON_RECORD_LINES: u64 = 20;
pub const MAX_NDJSON_RECORD_LINES: u64 = 4_000_000;
pub const MAX_TRACKED_NAMES: usize = 2_000_000;
pub const MAX_TRACKED_CONST_EXPRS: usize = 2_000_000;
pub const MAX_COMPILE_EXCERPT_BYTES: usize = 320;
pub const MAX_COMPILE_DIAG_BYTES: usize = 512;

fn parse_checker_decl_count(
    output: &str,
    prefix: &str,
    suffix: &str,
    exact_suffix: bool,
    min_decls: u64,
) -> Option<u64> {
    let mut found: Option<u64> = None;
    for line in output.lines() {
        let Some(rest) = line.trim().strip_prefix(prefix) else {
            continue;
        };
        let num_part = if exact_suffix {
            let Some(num) = rest.strip_suffix(suffix) else {
                continue;
            };
            num
        } else {
            let Some((num, tail)) = rest.split_once(suffix) else {
                continue;
            };
            // Fail closed if a summary line carries an unexpected/tampered trailing clause.
            if !(tail.is_empty() || tail.starts_with(" in ") || tail.starts_with(", ")) {
                return None;
            }
            num
        };
        let Ok(n) = num_part.trim().parse::<u64>() else {
            return None;
        };
        // Fail closed on below-floor counts or duplicate summary lines.
        if n < min_decls || found.is_some() {
            return None;
        }
        found = Some(n);
    }
    found
}

#[must_use]
pub fn parse_conron_accepted_declarations(output: &str, min_decls: u64) -> Option<u64> {
    parse_checker_decl_count(
        output,
        "con-ron: accepted ",
        " declarations (--verified)",
        true,
        min_decls,
    )
}

#[must_use]
pub fn parse_conleche_accepted_declarations(output: &str, min_decls: u64) -> Option<u64> {
    parse_checker_decl_count(
        output,
        "con-leche: accepted ",
        " declarations (--verified)",
        true,
        min_decls,
    )
}

#[must_use]
pub fn parse_nanoda_checked_declarations(output: &str, min_decls: u64) -> Option<u64> {
    parse_checker_decl_count(
        output,
        "Checked ",
        " declarations with no typechecker errors",
        false,
        min_decls,
    )
}

/// `(target_decl_present, axioms_found)` returned by streaming NDJSON audit.
pub type NdjsonAuditOutcome = (bool, Box<[Box<str>]>);

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    buf: &mut Vec<u8>,
    max_bytes: usize,
    path: &Path,
) -> Result<bool, VerifierError> {
    if max_bytes == 0 || max_bytes > MAX_NDJSON_LINE_BYTES {
        return Err(VerifierError::InvalidConfig(
            format!("NDJSON_LINE_BOUND_INVALID: {max_bytes} outside 1..={MAX_NDJSON_LINE_BYTES}")
                .into(),
        ));
    }
    buf.clear();
    loop {
        let available = reader.fill_buf().map_err(|source| VerifierError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        if available.is_empty() {
            return Ok(!buf.is_empty());
        }
        if let Some(pos) = available.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len().saturating_add(take) > max_bytes {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_LINE_TOO_LARGE: line exceeds {max_bytes} bytes").into(),
                ));
            }
            buf.extend_from_slice(&available[..take]);
            reader.consume(take);
            return Ok(true);
        }
        let len = available.len();
        if buf.len().saturating_add(len) > max_bytes {
            return Err(VerifierError::InvalidConfig(
                format!("NDJSON_LINE_TOO_LARGE: line exceeds {max_bytes} bytes").into(),
            ));
        }
        buf.extend_from_slice(available);
        reader.consume(len);
    }
}

/// Audits `leanexport` NDJSON streamingly: bounds line length (`<= 1 MiB`), name depth (`<= 64`),
/// name heap bytes, and tracked const expressions (`<= 2_000_000`), rejects `"isUnsafe": true`,
/// enforces `axiom_profile`, and confirms `target_decl` is `"thm"` with `Spec.TargetStatement` type.
pub fn audit_ndjson_export_stream(
    export_path: &Path,
    target_decl: &str,
    axiom_profile: AxiomProfile,
    max_name_heap_bytes: usize,
) -> Result<NdjsonAuditOutcome, VerifierError> {
    audit_ndjson_export_stream_typed(
        export_path,
        target_decl,
        Some(EXPECTED_TARGET_TYPE_CONST),
        axiom_profile,
        max_name_heap_bytes,
    )
}

/// Audits `leanexport` NDJSON streamingly with optional strict type-constant checking on `target_decl`.
pub fn audit_ndjson_export_stream_typed(
    export_path: &Path,
    target_decl: &str,
    expected_type_const: Option<&str>,
    axiom_profile: AxiomProfile,
    max_name_heap_bytes: usize,
) -> Result<NdjsonAuditOutcome, VerifierError> {
    audit_ndjson_export_stream_bounded(
        export_path,
        target_decl,
        expected_type_const,
        axiom_profile,
        max_name_heap_bytes,
        MAX_NDJSON_LINE_BYTES,
        MAX_NDJSON_RECORD_LINES,
    )
}

/// Audits `leanexport` NDJSON streamingly with explicit finite validation on name heap, line, and record bounds.
pub fn audit_ndjson_export_stream_bounded(
    export_path: &Path,
    target_decl: &str,
    expected_type_const: Option<&str>,
    axiom_profile: AxiomProfile,
    max_name_heap_bytes: usize,
    max_line_bytes: usize,
    max_record_lines: u64,
) -> Result<NdjsonAuditOutcome, VerifierError> {
    if !(MIN_NAME_HEAP_BYTES..=MAX_NAME_HEAP_BYTES).contains(&max_name_heap_bytes) {
        return Err(VerifierError::InvalidConfig(
            format!(
                "NDJSON_NAME_HEAP_BOUND_INVALID: {max_name_heap_bytes} outside {MIN_NAME_HEAP_BYTES}..={MAX_NAME_HEAP_BYTES}"
            )
            .into(),
        ));
    }
    if !(MIN_NDJSON_LINE_BYTES..=MAX_NDJSON_LINE_BYTES).contains(&max_line_bytes) {
        return Err(VerifierError::InvalidConfig(
            format!(
                "NDJSON_LINE_BOUND_INVALID: {max_line_bytes} outside {MIN_NDJSON_LINE_BYTES}..={MAX_NDJSON_LINE_BYTES}"
            )
            .into(),
        ));
    }
    if !(MIN_NDJSON_RECORD_LINES..=MAX_NDJSON_RECORD_LINES).contains(&max_record_lines) {
        return Err(VerifierError::InvalidConfig(
            format!(
                "NDJSON_RECORD_BOUND_INVALID: {max_record_lines} outside {MIN_NDJSON_RECORD_LINES}..={MAX_NDJSON_RECORD_LINES}"
            )
            .into(),
        ));
    }

    let f = File::open(export_path).map_err(|source| VerifierError::Io {
        path: export_path.to_path_buf(),
        source,
    })?;
    let mut reader = BufReader::new(f);
    let mut line_buf: Vec<u8> = Vec::with_capacity(4_096);
    let mut names: HashMap<u64, (Box<str>, u16)> = HashMap::with_capacity(4_096);
    names.insert(0, ("".into(), 0));
    let mut const_exprs: HashMap<u64, (u64, usize)> = HashMap::with_capacity(4_096);
    let mut total_name_bytes = 0_usize;
    let mut axioms_found: Vec<Box<str>> = Vec::new();
    let mut target_found = false;
    let mut expected_type_def_seen = false;
    let mut record_lines = 0_u64;

    while read_bounded_line(&mut reader, &mut line_buf, max_line_bytes, export_path)? {
        let line = std::str::from_utf8(&line_buf).map_err(|_| {
            VerifierError::InvalidConfig("NDJSON_INVALID_UTF8: non-UTF-8 line in leanexport".into())
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        record_lines = record_lines.saturating_add(1);
        if record_lines > max_record_lines {
            return Err(VerifierError::InvalidConfig(
                format!("NDJSON_RECORD_CAP_EXCEEDED: > {max_record_lines} records").into(),
            ));
        }
        let val: Value = serde_json::from_str(trimmed).map_err(|_| {
            VerifierError::InvalidConfig("NDJSON_MALFORMED_LINE: invalid JSON in leanexport".into())
        })?;

        if let Some(idx) = val.get("in").and_then(Value::as_u64) {
            let (full, depth) = if let Some(s_obj) = val.get("str") {
                let pre = s_obj.get("pre").and_then(Value::as_u64).unwrap_or(0);
                let seg = s_obj.get("str").and_then(Value::as_str).unwrap_or("");
                match names.get(&pre) {
                    Some((p, d)) if !p.is_empty() => (format!("{p}.{seg}"), d.saturating_add(1)),
                    _ => (seg.to_owned(), 1),
                }
            } else if let Some(n_obj) = val.get("num") {
                let pre = n_obj.get("pre").and_then(Value::as_u64).unwrap_or(0);
                let seg = n_obj.get("i").and_then(Value::as_u64).unwrap_or(0);
                match names.get(&pre) {
                    Some((p, d)) if !p.is_empty() => (format!("{p}.{seg}"), d.saturating_add(1)),
                    _ => (seg.to_string(), 1),
                }
            } else {
                continue;
            };
            if depth > MAX_NAME_CHAIN_DEPTH {
                return Err(VerifierError::InvalidConfig(
                    "NDJSON_NAME_DEPTH_EXCEEDED: hierarchical name depth > 64".into(),
                ));
            }
            total_name_bytes = total_name_bytes.saturating_add(full.len());
            if total_name_bytes > max_name_heap_bytes {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_NAME_HEAP_CAP_EXCEEDED: > {max_name_heap_bytes} bytes").into(),
                ));
            }
            if !names.contains_key(&idx) && names.len() >= MAX_TRACKED_NAMES {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_NAME_CAP_EXCEEDED: > {MAX_TRACKED_NAMES} tracked names").into(),
                ));
            }
            names.insert(idx, (full.into_boxed_str(), depth));
            continue;
        }

        if let Some(ie) = val.get("ie").and_then(Value::as_u64) {
            if let Some(const_obj) = val.get("const") {
                let name_id = const_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
                let us_len = const_obj
                    .get("us")
                    .and_then(Value::as_array)
                    .map_or(usize::MAX, Vec::len);
                if !const_exprs.contains_key(&ie) && const_exprs.len() >= MAX_TRACKED_CONST_EXPRS {
                    return Err(VerifierError::InvalidConfig(
                        format!(
                            "NDJSON_CONST_EXPR_CAP_EXCEEDED: > {MAX_TRACKED_CONST_EXPRS} tracked const exprs"
                        )
                        .into(),
                    ));
                }
                const_exprs.insert(ie, (name_id, us_len));
            }
            continue;
        }

        for kind in ["axiom", "def", "opaque", "thm"] {
            if let Some(k_obj) = val.get(kind) {
                let is_unsafe = k_obj.get("isUnsafe").and_then(Value::as_bool) == Some(true)
                    || (kind == "def"
                        && k_obj.get("safety").and_then(Value::as_str) == Some("unsafe"));
                if is_unsafe {
                    return Err(VerifierError::ImmutableViolation(
                        format!("NDJSON_UNSAFE_DECL: unsafe '{kind}' in kernel export").into(),
                    ));
                }
            }
        }

        if let Some(ax_obj) = val.get("axiom") {
            let name_id = ax_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
            let ax_name = names
                .get(&name_id)
                .map(|(s, _)| s.as_ref())
                .unwrap_or("<unresolved>");
            if !axiom_profile.allowed_axioms().contains(&ax_name) {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_FORBIDDEN_AXIOM: '{ax_name}' disallowed in {axiom_profile:?}")
                        .into(),
                ));
            }
            if !axioms_found.iter().any(|a| a.as_ref() == ax_name) {
                axioms_found.push(ax_name.into());
            }
            continue;
        }

        if let Some(def_obj) = val.get("def") {
            if let Some(expected) = expected_type_const {
                let name_id = def_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
                if names.get(&name_id).map(|(s, _)| s.as_ref()) == Some(expected) {
                    expected_type_def_seen = true;
                }
            }
            continue;
        }

        if let Some(thm_obj) = val.get("thm") {
            let name_id = thm_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
            if names.get(&name_id).map(|(s, _)| s.as_ref()) == Some(target_decl) {
                let lp_empty = thm_obj
                    .get("levelParams")
                    .and_then(Value::as_array)
                    .is_some_and(Vec::is_empty);
                if !lp_empty {
                    return Err(VerifierError::InvalidConfig(
                        format!(
                            "NDJSON_TARGET_UNIV_POLY: '{target_decl}' must have empty levelParams"
                        )
                        .into(),
                    ));
                }
                if let Some(expected) = expected_type_const {
                    let type_ok = thm_obj
                        .get("type")
                        .and_then(Value::as_u64)
                        .and_then(|type_id| const_exprs.get(&type_id))
                        .is_some_and(|&(type_name_id, us_len)| {
                            us_len == 0
                                && names.get(&type_name_id).map(|(s, _)| s.as_ref())
                                    == Some(expected)
                        });
                    if !type_ok {
                        return Err(VerifierError::InvalidConfig(
                            format!(
                                "NDJSON_TARGET_TYPE_MISMATCH: '{target_decl}' type is not non-polymorphic '{expected}'"
                            )
                            .into(),
                        ));
                    }
                }
                target_found = true;
            }
        }
    }

    if target_found {
        if let Some(expected) = expected_type_const {
            if !expected_type_def_seen {
                return Err(VerifierError::InvalidConfig(
                    format!(
                        "NDJSON_TARGET_TYPE_DEF_MISSING: '{expected}' was not exported as 'def'"
                    )
                    .into(),
                ));
            }
        }
    }

    if record_lines < MIN_NDJSON_RECORD_LINES {
        return Ok((false, axioms_found.into_boxed_slice()));
    }
    Ok((target_found, axioms_found.into_boxed_slice()))
}

fn truncate_utf8_bounded(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_owned();
    }
    let suffix = "...";
    let cap = max_bytes.saturating_sub(suffix.len());
    let mut end = cap;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    let mut out = s[..end].to_owned();
    out.push_str(suffix);
    out
}

fn parse_module_line_col<'a>(line: &'a str, module_file: &str) -> Option<(u64, u64, &'a str)> {
    let pos = line.find(module_file)?;
    let after_mod = &line[pos + module_file.len()..];
    let rest = after_mod.strip_prefix(':')?;
    let (line_num_s, rest) = rest.split_once(':')?;
    let (col_num_s, msg) = rest.split_once(':')?;
    let line_num = line_num_s.trim().parse::<u64>().ok()?;
    let col_num = col_num_s.trim().parse::<u64>().ok()?;
    Some((line_num, col_num, msg.trim()))
}

/// Extracts a bounded, DLP-sanitized Lean diagnostic highlight naming the failing module and
/// `line:col` location (when emitted) for `TRIPLE_COMPILE_FAIL`.
#[must_use]
pub fn extract_lean_compile_excerpt(
    raw: &str,
    module_file: &str,
    timed_out: bool,
    scratch_dir: &Path,
    extra_markers: &[Box<str>],
) -> Box<str> {
    let sanitized = sanitize_diagnostics(raw, scratch_dir, extra_markers);
    if sanitized.as_ref() == "[REDACTED_BY_DLP_SCANNER]" {
        return sanitized;
    }
    if timed_out && sanitized.is_empty() {
        return truncate_utf8_bounded(
            &format!("[{module_file} @ timeout] compilation exceeded timeout"),
            MAX_COMPILE_DIAG_BYTES,
        )
        .into_boxed_str();
    }

    let lines: Vec<&str> = sanitized
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.is_empty() {
        return truncate_utf8_bounded(
            &format!("[{module_file}] compilation failed with empty output"),
            MAX_COMPILE_DIAG_BYTES,
        )
        .into_boxed_str();
    }

    let error_idx = lines
        .iter()
        .position(|l| parse_module_line_col(l, module_file).is_some() && l.contains("error"))
        .or_else(|| lines.iter().position(|l| l.contains(": error:")))
        .or_else(|| {
            lines
                .iter()
                .position(|l| parse_module_line_col(l, module_file).is_some())
        })
        .unwrap_or(0);

    let primary = lines[error_idx];
    let continuation: String = lines[error_idx + 1..]
        .iter()
        .take(2)
        .copied()
        .collect::<Vec<_>>()
        .join(" | ");

    let formatted = if let Some((ln, col, msg)) = parse_module_line_col(primary, module_file) {
        let excerpt_raw = if continuation.is_empty() {
            msg.to_owned()
        } else {
            format!("{msg} | {continuation}")
        };
        let excerpt = truncate_utf8_bounded(&excerpt_raw, MAX_COMPILE_EXCERPT_BYTES);
        format!("[{module_file} @ {ln}:{col}] {excerpt}")
    } else {
        let excerpt_raw = if continuation.is_empty() {
            primary.to_owned()
        } else {
            format!("{primary} | {continuation}")
        };
        let excerpt = truncate_utf8_bounded(&excerpt_raw, MAX_COMPILE_EXCERPT_BYTES);
        format!("[{module_file}] {excerpt}")
    };

    truncate_utf8_bounded(&formatted, MAX_COMPILE_DIAG_BYTES).into_boxed_str()
}
