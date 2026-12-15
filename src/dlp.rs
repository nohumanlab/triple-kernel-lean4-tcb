//! Generic public secret, credential, and zero-width/BiDi obfuscation DLP scanner.

use crate::harness::{HARNESS_CHECKED_PREFIX, HARNESS_REFUTED_PREFIX, HARNESS_WITNESS_PREFIX};

pub const PUBLIC_SECRET_MARKERS_LOWER: &[(&str, &str)] = &[
    ("BEGIN OPENSSH PRIVATE KEY", "begin openssh private key"),
    ("BEGIN RSA PRIVATE KEY", "begin rsa private key"),
    ("BEGIN EC PRIVATE KEY", "begin ec private key"),
    ("BEGIN PRIVATE KEY", "begin private key"),
    ("sk-ant-", "sk-ant-"),
    ("ghp_", "ghp_"),
    ("github_pat_", "github_pat_"),
    ("AKIA", "akia"),
    ("AIzaSy", "aizasy"),
    ("hf_", "hf_"),
    ("rpa_", "rpa_"),
    ("Bearer ", "bearer "),
    (".env", ".env"),
    (HARNESS_CHECKED_PREFIX, HARNESS_CHECKED_PREFIX),
    (HARNESS_WITNESS_PREFIX, HARNESS_WITNESS_PREFIX),
    (HARNESS_REFUTED_PREFIX, HARNESS_REFUTED_PREFIX),
];

fn is_invisible_or_format_char(c: char) -> bool {
    matches!(
        c,
        '\u{00AD}'
            | '\u{034F}'
            | '\u{061C}'
            | '\u{180E}'
            | '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2060}'..='\u{206F}'
            | '\u{FE00}'..='\u{FE0F}'
            | '\u{FEFF}'
            | '\u{FFF9}'..='\u{FFFB}'
    )
}

fn normalize_for_dlp_lower(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut in_ws = true;
    for c in text.chars() {
        if (c.is_control() && !c.is_whitespace()) || is_invisible_or_format_char(c) {
            continue;
        }
        if c.is_whitespace() {
            if !in_ws {
                out.push(' ');
                in_ws = true;
            }
        } else {
            out.push(c.to_ascii_lowercase());
            in_ws = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

fn contains_short_boundary_marker(lower_haystack: &str, lower_marker: &str) -> bool {
    let bytes = lower_haystack.as_bytes();
    let mlen = lower_marker.len();
    let mut start = 0;
    while let Some(rel) = lower_haystack[start..].find(lower_marker) {
        let idx = start + rel;
        let prev_ok = idx == 0 || !bytes[idx - 1].is_ascii_alphanumeric();
        if prev_ok {
            if lower_marker == ".env" {
                let end = idx + mlen;
                let next_ok = end == bytes.len()
                    || (!bytes[end].is_ascii_alphanumeric() && bytes[end] != b'_');
                if next_ok {
                    return true;
                }
            } else {
                return true;
            }
        }
        start = idx + 1;
    }
    false
}

fn matches_marker(lower_norm: &str, lower_raw: &str, lower_marker: &str) -> bool {
    if lower_marker.len() <= 4 {
        contains_short_boundary_marker(lower_norm, lower_marker)
            || contains_short_boundary_marker(lower_raw, lower_marker)
    } else {
        lower_norm.contains(lower_marker) || lower_raw.contains(lower_marker)
    }
}

/// Scans `text` against standard public secret/token markers and optional caller-defined markers
/// after stripping zero-width and BiDi Unicode control characters.
pub fn scan_dlp_markers(
    field: &str,
    text: &str,
    extra_forbidden_markers: &[Box<str>],
) -> Result<(), Box<str>> {
    let lower_norm = normalize_for_dlp_lower(text);
    let lower_raw = text.to_ascii_lowercase();

    for &(display, ml) in PUBLIC_SECRET_MARKERS_LOWER {
        if matches_marker(&lower_norm, &lower_raw, ml) {
            return Err(format!("DLP_REJECT({field}): matched forbidden marker '{display}'").into());
        }
    }
    for custom in extra_forbidden_markers {
        let trimmed = custom.trim();
        if trimmed.is_empty() {
            continue;
        }
        let ml = trimmed.to_ascii_lowercase();
        if matches_marker(&lower_norm, &lower_raw, &ml) {
            return Err(
                format!("DLP_REJECT({field}): matched custom forbidden marker '{trimmed}'").into(),
            );
        }
    }
    Ok(())
}
