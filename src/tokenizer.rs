//! Zero-copy stateful Lean 4 tokenizer (`&str` byte-cursor + `Cow`) and `def witness` extractor.

use std::borrow::Cow;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LexToken<'a> {
    Ident {
        raw: Cow<'a, str>,
        had_guillemet: bool,
    },
    Number(Cow<'a, str>),
    HashCmd(&'a str),
    AttrBlock(&'a str),
    Symbol(char),
}

struct StrCursor<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> StrCursor<'a> {
    #[inline]
    fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    #[inline]
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    #[inline]
    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    #[inline]
    fn starts_with(&self, pat: &str) -> bool {
        self.rest().starts_with(pat)
    }

    #[inline]
    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    #[inline]
    fn advance_bytes(&mut self, n: usize) {
        self.pos += n;
    }
}

fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?')
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

/// Tokenizes Lean 4 source directly over `&str` without allocating a `Vec<char>`, while enforcing
/// balanced nested `/- ... -/` comments, closed strings, valid char escapes, safe `@[...]` syntax,
/// guillemet detection, and witness header extraction.
pub fn tokenize_lean4<'a>(
    src: &'a str,
    reasons: &mut Vec<Box<str>>,
    witness_json: &mut Option<Box<str>>,
) -> Vec<LexToken<'a>> {
    let mut cur = StrCursor::new(src);
    let mut tokens = Vec::with_capacity(src.len() / 6);

    while let Some(c) = cur.peek() {
        if c.is_whitespace() {
            cur.bump();
            continue;
        }

        if cur.starts_with("--") {
            cur.advance_bytes(2);
            let start = cur.pos;
            while let Some(ch) = cur.peek() {
                if ch == '\n' {
                    break;
                }
                cur.bump();
            }
            let trimmed = cur.src[start..cur.pos].trim();
            let extracted = trimmed
                .strip_prefix("NHL_WITNESS_JSON:")
                .or_else(|| trimmed.strip_prefix("WITNESS_JSON:"));
            if let Some(rest) = extracted {
                if witness_json.is_none() {
                    *witness_json = Some(rest.trim().into());
                }
            }
            continue;
        }

        if cur.starts_with("/-") {
            let mut depth = 1_u32;
            cur.advance_bytes(2);
            while !cur.is_eof() && depth > 0 {
                if cur.starts_with("/-") {
                    depth += 1;
                    cur.advance_bytes(2);
                } else if cur.starts_with("-/") {
                    depth -= 1;
                    cur.advance_bytes(2);
                } else {
                    cur.bump();
                }
            }
            if depth != 0 {
                reasons.push("LEX_UNCLOSED_BLOCK_COMMENT: unclosed '/-' block comment".into());
                break;
            }
            continue;
        }

        if cur.starts_with("-/") {
            reasons.push("LEX_STRAY_BLOCK_COMMENT_END: unmatched '-/'".into());
            cur.advance_bytes(2);
            continue;
        }

        if c == '"' {
            cur.bump();
            let mut closed = false;
            while let Some(ch) = cur.bump() {
                if ch == '\\' {
                    cur.bump();
                } else if ch == '"' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                reasons.push("LEX_UNCLOSED_STRING: unclosed string literal".into());
                break;
            }
            continue;
        }

        if c == '\'' {
            cur.bump();
            match cur.peek() {
                None | Some('\'' | '\n' | '\r') => {
                    reasons.push("LEX_MALFORMED_CHAR_LITERAL: empty or newline char literal".into());
                    continue;
                }
                Some('\\') => {
                    cur.bump();
                    let Some(esc) = cur.bump() else {
                        reasons.push(
                            "LEX_MALFORMED_CHAR_LITERAL: dangling escape in char literal".into(),
                        );
                        break;
                    };
                    match esc {
                        'x' => {
                            for _ in 0..2 {
                                if cur.peek().is_some_and(|ch| ch.is_ascii_hexdigit()) {
                                    cur.bump();
                                } else {
                                    reasons.push(
                                        "LEX_MALFORMED_CHAR_LITERAL: invalid \\xHH escape".into(),
                                    );
                                }
                            }
                        }
                        'u' => {
                            for _ in 0..4 {
                                if cur.peek().is_some_and(|ch| ch.is_ascii_hexdigit()) {
                                    cur.bump();
                                } else {
                                    reasons.push(
                                        "LEX_MALFORMED_CHAR_LITERAL: invalid \\uHHHH escape".into(),
                                    );
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Some(_) => {
                    cur.bump();
                }
            }
            if cur.peek() == Some('\'') {
                cur.bump();
            } else {
                reasons.push("LEX_MALFORMED_CHAR_LITERAL: missing closing single quote".into());
                break;
            }
            continue;
        }

        if cur.starts_with("@[") {
            cur.advance_bytes(2);
            let start = cur.pos;
            let mut bracket_depth = 1_u32;
            while let Some(ch) = cur.peek() {
                if ch == '"' || ch == '\'' || cur.starts_with("/-") || cur.starts_with("--") {
                    reasons.push(
                        "LEX_UNSAFE_ATTRIBUTE_SYNTAX: quotes/comments forbidden in '@[...]'".into(),
                    );
                    break;
                }
                if ch == '[' {
                    bracket_depth += 1;
                } else if ch == ']' {
                    bracket_depth -= 1;
                    if bracket_depth == 0 {
                        break;
                    }
                }
                cur.bump();
            }
            if bracket_depth != 0 {
                reasons.push("LEX_UNCLOSED_ATTRIBUTE: unclosed '@[' attribute".into());
                break;
            }
            tokens.push(LexToken::AttrBlock(&cur.src[start..cur.pos]));
            cur.bump();
            continue;
        }

        if c == '#' {
            let next_ch = cur.rest()[1..].chars().next();
            if next_ch.is_some_and(|ch| ch.is_alphabetic() || ch == '_') {
                let start = cur.pos;
                cur.bump();
                while let Some(ch) = cur.peek() {
                    if ch.is_alphanumeric() || ch == '_' {
                        cur.bump();
                    } else {
                        break;
                    }
                }
                tokens.push(LexToken::HashCmd(&cur.src[start..cur.pos]));
                continue;
            }
        }

        if c.is_ascii_digit() {
            let start = cur.pos;
            let mut has_underscore = false;
            while let Some(ch) = cur.peek() {
                if ch.is_ascii_digit() {
                    cur.bump();
                } else if ch == '_' {
                    has_underscore = true;
                    cur.bump();
                } else {
                    break;
                }
            }
            let slice = &cur.src[start..cur.pos];
            let num = if has_underscore {
                Cow::Owned(slice.chars().filter(|&ch| ch != '_').collect())
            } else {
                Cow::Borrowed(slice)
            };
            tokens.push(LexToken::Number(num));
            continue;
        }

        if is_ident_start(c) || c == '«' {
            let start = cur.pos;
            let mut owned: Option<String> = None;
            let mut had_guillemet = false;
            while let Some(ch) = cur.peek() {
                if ch == '«' {
                    had_guillemet = true;
                    let buf = owned.get_or_insert_with(|| cur.src[start..cur.pos].to_owned());
                    cur.bump();
                    let mut closed = false;
                    while let Some(inner) = cur.bump() {
                        if inner == '»' {
                            closed = true;
                            break;
                        }
                        buf.push(inner);
                    }
                    if !closed {
                        reasons.push("LEX_UNCLOSED_GUILLEMET: unclosed '«' identifier".into());
                        break;
                    }
                    if cur.peek() == Some('.') {
                        buf.push('.');
                        cur.bump();
                    } else {
                        break;
                    }
                } else if is_ident_continue(ch) {
                    cur.bump();
                    if let Some(buf) = owned.as_mut() {
                        buf.push(ch);
                    }
                } else {
                    break;
                }
            }
            let raw = match owned {
                Some(s) => Cow::Owned(s),
                None => Cow::Borrowed(&cur.src[start..cur.pos]),
            };
            if raw.ends_with('!') && cur.peek() == Some('"') {
                reasons.push(
                    format!("STATIC_INTERPOLATED_STRING_BLOCK: '{raw}\"...\"' forbidden").into(),
                );
            }
            tokens.push(LexToken::Ident { raw, had_guillemet });
            continue;
        }

        cur.bump();
        tokens.push(LexToken::Symbol(c));
    }

    tokens
}

/// Extracts integer elements from `def witness ... := [n0, n1, ...]` and rejects duplicates.
pub fn extract_witness_from_tokens(
    tokens: &[LexToken<'_>],
    reasons: &mut Vec<Box<str>>,
) -> Option<Vec<i64>> {
    let mut found: Option<Vec<i64>> = None;
    let mut idx = 0;
    while idx < tokens.len() {
        if let LexToken::Ident { raw, .. } = &tokens[idx] {
            if matches!(raw.as_ref(), "def" | "abbrev") {
                if let Some(LexToken::Ident { raw: name, .. }) = tokens.get(idx + 1) {
                    if name.as_ref() == "witness" {
                        if found.is_some() {
                            reasons.push(
                                "STATIC_DUPLICATE_WITNESS: multiple 'def witness' forbidden".into(),
                            );
                            return None;
                        }
                        let mut k = idx + 2;
                        let mut saw_assign = false;
                        while k + 1 < tokens.len() {
                            if tokens[k] == LexToken::Symbol(':')
                                && tokens[k + 1] == LexToken::Symbol('=')
                            {
                                saw_assign = true;
                                k += 2;
                                break;
                            }
                            k += 1;
                        }
                        if saw_assign && tokens.get(k) == Some(&LexToken::Symbol('[')) {
                            k += 1;
                            let mut vals = Vec::new();
                            let mut valid = true;
                            while k < tokens.len() {
                                match &tokens[k] {
                                    LexToken::Symbol(']') => {
                                        found = Some(vals);
                                        break;
                                    }
                                    LexToken::Symbol(',') => k += 1,
                                    LexToken::Symbol('-') => {
                                        if let Some(LexToken::Number(ns)) = tokens.get(k + 1) {
                                            if let Some(v) = ns
                                                .parse::<i128>()
                                                .ok()
                                                .and_then(|u| i64::try_from(-u).ok())
                                            {
                                                vals.push(v);
                                                k += 2;
                                                continue;
                                            }
                                        }
                                        valid = false;
                                        break;
                                    }
                                    LexToken::Number(ns) => {
                                        if let Ok(v) = ns.parse::<i64>() {
                                            vals.push(v);
                                            k += 1;
                                        } else {
                                            valid = false;
                                            break;
                                        }
                                    }
                                    _ => {
                                        valid = false;
                                        break;
                                    }
                                }
                            }
                            if !valid {
                                found = None;
                            }
                        }
                    }
                }
            }
        }
        idx += 1;
    }
    found
}
