//! Deterministic FrozenSpan AST/token normalizer and SHA-256 digester.
//!
//! Strips comments and insignificant whitespace according to source language syntax while
//! preserving identifiers, numeric literals, string/char literals, and operators so cosmetic
//! formatting edits cannot disguise logic changes.

use std::path::Path;

use crate::sha256::Sha256Hasher;

#[derive(Clone, Copy, PartialEq, Eq)]
enum CommentStyle {
    CStyle { nested_block: bool },
    Hash,
    Lean,
}

fn comment_style_for_path(path: &Path) -> CommentStyle {
    let ext = path
        .extension()
        .and_then(|s| s.to_str())
        .map(str::to_ascii_lowercase);
    match ext.as_deref() {
        Some("py" | "triton" | "sh") => CommentStyle::Hash,
        Some("lean") => CommentStyle::Lean,
        Some("rs") => CommentStyle::CStyle { nested_block: true },
        _ => CommentStyle::CStyle {
            nested_block: false,
        },
    }
}

fn feed_token(hasher: &mut Sha256Hasher, token: &str, count: &mut u64) {
    hasher.update(&(token.len() as u64).to_le_bytes());
    hasher.update(token.as_bytes());
    *count = count.saturating_add(1);
}

fn skip_until_newline(src: &str, pos: &mut usize) {
    if let Some(rel) = src[*pos..].find('\n') {
        *pos += rel + 1;
    } else {
        *pos = src.len();
    }
}

fn skip_block_comment(src: &str, pos: &mut usize, open: &str, close: &str, nested: bool) {
    let mut depth = 1_u32;
    *pos += open.len();
    while *pos < src.len() && depth > 0 {
        if nested && src[*pos..].starts_with(open) {
            depth = depth.saturating_add(1);
            *pos += open.len();
        } else if src[*pos..].starts_with(close) {
            depth -= 1;
            *pos += close.len();
        } else if let Some(ch) = src[*pos..].chars().next() {
            *pos += ch.len_utf8();
        } else {
            break;
        }
    }
}

fn scan_quoted_literal(src: &str, pos: &mut usize, quote: char, allow_triple: bool) -> usize {
    let start = *pos;
    let triple = if quote == '"' { "\"\"\"" } else { "'''" };
    if allow_triple && src[*pos..].starts_with(triple) {
        *pos += 3;
        while *pos < src.len() {
            if src[*pos..].starts_with(triple) {
                *pos += 3;
                return *pos - start;
            }
            if src[*pos..].starts_with('\\') {
                *pos += 1;
                if let Some(ch) = src[*pos..].chars().next() {
                    *pos += ch.len_utf8();
                }
            } else if let Some(ch) = src[*pos..].chars().next() {
                *pos += ch.len_utf8();
            } else {
                break;
            }
        }
        return *pos - start;
    }
    *pos += quote.len_utf8();
    while *pos < src.len() {
        let Some(ch) = src[*pos..].chars().next() else {
            break;
        };
        *pos += ch.len_utf8();
        if ch == '\\' {
            if let Some(esc) = src[*pos..].chars().next() {
                *pos += esc.len_utf8();
            }
        } else if ch == quote {
            break;
        }
    }
    *pos - start
}

fn try_scan_char_literal(src: &str, pos: usize) -> Option<usize> {
    let mut chars = src[pos..].chars();
    if chars.next() != Some('\'') {
        return None;
    }
    let first = chars.next()?;
    if first == '\'' || first == '\n' {
        return None;
    }
    if first == '\\' {
        let esc = chars.next()?;
        let close = chars.next()?;
        return (close == '\'').then_some(3 + esc.len_utf8());
    }
    (chars.next() == Some('\'')).then_some(2 + first.len_utf8())
}

/// Computes a deterministic FrozenSpan AST/token SHA-256 digest and token count.
#[must_use]
pub fn compute_frozen_span_digest(kernel_path: &Path, kernel_bytes: &[u8]) -> (Box<str>, u64) {
    let Ok(src) = std::str::from_utf8(kernel_bytes) else {
        let mut h = Sha256Hasher::new();
        h.update(b"cswrld.frozen_span.bin.v1\0");
        h.update(kernel_bytes);
        return (h.finalize_hex(), kernel_bytes.len() as u64);
    };

    let style = comment_style_for_path(kernel_path);
    let mut hasher = Sha256Hasher::new();
    hasher.update(b"cswrld.frozen_span.v1\0");
    let mut count = 0_u64;
    let mut pos = 0_usize;

    while pos < src.len() {
        let rest = &src[pos..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            pos += ch.len_utf8();
            continue;
        }
        match style {
            CommentStyle::CStyle { nested_block } => {
                if rest.starts_with("//") {
                    skip_until_newline(src, &mut pos);
                    continue;
                }
                if rest.starts_with("/*") {
                    skip_block_comment(src, &mut pos, "/*", "*/", nested_block);
                    continue;
                }
            }
            CommentStyle::Hash if ch == '#' => {
                skip_until_newline(src, &mut pos);
                continue;
            }
            CommentStyle::Lean => {
                if rest.starts_with("--") {
                    skip_until_newline(src, &mut pos);
                    continue;
                }
                if rest.starts_with("/-") {
                    skip_block_comment(src, &mut pos, "/-", "-/", true);
                    continue;
                }
            }
            _ => {}
        }

        if ch == '"' || (ch == '\'' && matches!(style, CommentStyle::Hash)) {
            let start = pos;
            let len = scan_quoted_literal(src, &mut pos, ch, matches!(style, CommentStyle::Hash));
            feed_token(&mut hasher, &src[start..start + len], &mut count);
            continue;
        }
        if ch == '\'' {
            if let Some(len) = try_scan_char_literal(src, pos) {
                feed_token(&mut hasher, &src[pos..pos + len], &mut count);
                pos += len;
                continue;
            }
        }
        if ch.is_alphabetic() || ch == '_' {
            let start = pos;
            pos += ch.len_utf8();
            while let Some(c) = src[pos..].chars().next() {
                if c.is_alphanumeric() || c == '_' {
                    pos += c.len_utf8();
                } else {
                    break;
                }
            }
            feed_token(&mut hasher, &src[start..pos], &mut count);
            continue;
        }
        if ch.is_ascii_digit() {
            let start = pos;
            pos += 1;
            while let Some(c) = src[pos..].chars().next() {
                let is_frac_dot = c == '.'
                    && src[pos + 1..]
                        .chars()
                        .next()
                        .is_some_and(|n| n.is_ascii_digit());
                if c.is_ascii_alphanumeric() || c == '_' || is_frac_dot {
                    pos += 1;
                } else {
                    break;
                }
            }
            feed_token(&mut hasher, &src[start..pos], &mut count);
            continue;
        }

        const TWO_CHAR_OPS: &[&str] = &[
            "==", "!=", "<=", ">=", "&&", "||", "::", "->", "=>", "+=", "-=", "*=", "/=", "%=",
            "&=", "|=", "^=", "<<", ">>", "++", "--",
        ];
        if let Some(op) = TWO_CHAR_OPS.iter().copied().find(|op| rest.starts_with(op)) {
            feed_token(&mut hasher, op, &mut count);
            pos += op.len();
        } else {
            let end = pos + ch.len_utf8();
            feed_token(&mut hasher, &src[pos..end], &mut count);
            pos = end;
        }
    }
    (hasher.finalize_hex(), count)
}
