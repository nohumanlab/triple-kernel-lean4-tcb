//! Stage 1 — Fail-closed static anti-tamper & DLP gate over tokenized Lean 4 proofs.

use serde::{Deserialize, Serialize};

use crate::dlp::scan_dlp_markers;
use crate::tokenizer::{extract_witness_from_tokens, tokenize_lean4, LexToken};

pub const MAX_DELIM_DEPTH: usize = 512;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ToolchainTier {
    #[default]
    TierACore,
    TierBMathlib,
}

const ALWAYS_FORBIDDEN_IDENT_SEGMENTS: &[&str] = &[
    "sorry",
    "admit",
    "sorryAx",
    "native_decide",
    "axiom",
    "constant",
    "opaque",
    "unsafe",
    "partial",
    "extern",
    "implemented_by",
    "csimp",
    "builtin_init",
    "macro_inline",
    "elab",
    "elab_rules",
    "command_elab",
    "term_elab",
    "delab",
    "app_delab",
    "unexpander",
    "app_unexpander",
    "macro_rules",
    "declare_syntax_cat",
    "initialize",
    "builtin_initialize",
    "run_cmd",
    "run_meta",
    "by_elab",
    "include_str",
    "include_bin",
    "dbg_trace",
    "dbgSleep",
    "dbgStackTrace",
    "set_option",
    "Lean",
    "Lake",
    "IO",
    "System",
];

const COMMAND_ONLY_FORBIDDEN_KEYWORDS: &[&str] = &[
    "attribute",
    "macro",
    "syntax",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "module",
];

fn matching_closer(open: char) -> Option<char> {
    match open {
        '(' => Some(')'),
        '{' => Some('}'),
        '[' => Some(']'),
        '⟨' => Some('⟩'),
        _ => None,
    }
}

/// Strict allowlist of unambiguous expression/binder predecessors for `COMMAND_ONLY_FORBIDDEN_KEYWORDS`.
/// Any command keyword appearing at file/statement start, after `;`, after `import`/`namespace`/
/// `section`/`end`/modifiers (`local`/`scoped`/`private`/`protected`), or in an ambiguous position fails closed.
fn is_expression_or_binder_context(
    tokens: &[LexToken<'_>],
    idx: usize,
    delim_stack: &[char],
) -> bool {
    let prev = idx.checked_sub(1).and_then(|p| tokens.get(p));
    if matches!(prev, Some(LexToken::Symbol(';'))) {
        return false;
    }
    if !delim_stack.is_empty() {
        return true;
    }
    let Some(prev) = prev else {
        return false;
    };
    match prev {
        LexToken::Ident { raw, .. } => matches!(
            raw.as_ref(),
            "let"
                | "have"
                | "fun"
                | "λ"
                | "∀"
                | "∃"
                | "match"
                | "with"
                | "if"
                | "then"
                | "else"
                | "return"
                | "do"
                | "intro"
                | "intros"
                | "exists"
                | "exact"
                | "apply"
                | "refine"
                | "cases"
                | "induction"
                | "rcases"
                | "obtain"
                | "suffices"
                | "show"
        ),
        LexToken::Symbol(c) => matches!(
            c,
            ':' | ','
                | '='
                | '+'
                | '-'
                | '*'
                | '/'
                | '%'
                | '<'
                | '>'
                | '≤'
                | '≥'
                | '≠'
                | '∧'
                | '∨'
                | '¬'
                | '→'
                | '↔'
                | '|'
                | '@'
                | '↦'
        ),
        LexToken::Number(_) | LexToken::HashCmd(_) | LexToken::AttrBlock(_) => false,
    }
}

const ALLOWED_ATTRIBUTES: &[&str] = &[
    "simp",
    "ext",
    "reducible",
    "semireducible",
    "irreducible",
    "inline",
    "specialize",
];

const TACTIC_KEYWORDS: &[&str] = &[
    "intro",
    "intros",
    "exact",
    "apply",
    "refine",
    "rw",
    "simp",
    "omega",
    "decide",
    "cases",
    "rcases",
    "induction",
    "constructor",
    "left",
    "right",
    "have",
    "let",
    "calc",
    "contradiction",
    "trivial",
    "rfl",
    "assumption",
    "ext",
    "funext",
    "congr",
    "split",
    "specialize",
    "exists",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticScanReport {
    pub passed: bool,
    pub reasons: Box<[Box<str>]>,
    pub imports: Box<[Box<str>]>,
    pub tactic_count: u32,
    pub token_count: u32,
    pub witness_json_line: Option<Box<str>>,
    pub extracted_witness_list: Option<Vec<i64>>,
}

fn is_allowed_import(module_name: &str, tier: ToolchainTier) -> bool {
    if module_name == "Spec" {
        return true;
    }
    if module_name.contains("..") || module_name.starts_with('.') || module_name.contains('/') {
        return false;
    }
    let root = module_name.split('.').next().unwrap_or("");
    match tier {
        ToolchainTier::TierACore => matches!(root, "Init" | "Std"),
        ToolchainTier::TierBMathlib => {
            matches!(root, "Init" | "Std" | "Mathlib" | "Batteries" | "Aesop")
        }
    }
}

pub fn scan_candidate_proof(
    src: &str,
    tier: ToolchainTier,
    extra_forbidden_markers: &[Box<str>],
) -> StaticScanReport {
    let mut reasons: Vec<Box<str>> = Vec::new();
    let mut witness_json: Option<Box<str>> = None;

    if src.trim().is_empty() {
        reasons.push("EMPTY_CANDIDATE: candidate proof is empty".into());
        return StaticScanReport {
            passed: false,
            reasons: reasons.into_boxed_slice(),
            imports: Box::new([]),
            tactic_count: 0,
            token_count: 0,
            witness_json_line: None,
            extracted_witness_list: None,
        };
    }

    if let Err(dlp_err) = scan_dlp_markers("candidate_proof", src, extra_forbidden_markers) {
        reasons.push(dlp_err);
    }

    let tokens = tokenize_lean4(src, &mut reasons, &mut witness_json);
    let extracted_witness = extract_witness_from_tokens(&tokens, &mut reasons);

    let mut imports: Vec<Box<str>> = Vec::new();
    let mut in_import_header = true;
    let mut saw_namespace_candidate = false;
    let mut saw_end_candidate = false;
    let mut saw_solution_decl = false;
    let mut tactic_count: u32 = 0;
    let mut delim_stack: Vec<char> = Vec::new();
    let mut saw_unbalanced_delim = false;

    let mut idx = 0;
    while idx < tokens.len() {
        match &tokens[idx] {
            LexToken::HashCmd(cmd) => {
                reasons.push(format!("STATIC_FORBIDDEN_HASH_CMD: '{cmd}' forbidden").into());
                idx += 1;
            }
            LexToken::AttrBlock(attr_raw) => {
                for entry in attr_raw.split(',') {
                    let name = entry
                        .split_whitespace()
                        .next()
                        .unwrap_or("")
                        .trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
                    if !name.is_empty() && !ALLOWED_ATTRIBUTES.contains(&name) {
                        reasons.push(
                            format!("STATIC_FORBIDDEN_ATTRIBUTE: '@[{name}]' not allowed").into(),
                        );
                    }
                }
                idx += 1;
            }
            LexToken::Ident { raw, had_guillemet } => {
                if *had_guillemet {
                    reasons.push(
                        format!("STATIC_GUILLEMET_BLOCK: guillemet '«{raw}»' forbidden").into(),
                    );
                }
                let mut has_empty_seg = false;
                for seg in raw.split('.') {
                    if seg.is_empty() {
                        has_empty_seg = true;
                        continue;
                    }
                    let clean_seg = seg.trim_end_matches('!');
                    if ALWAYS_FORBIDDEN_IDENT_SEGMENTS.contains(&clean_seg)
                        || (matches!(clean_seg, "panic" | "unreachable") && seg.ends_with('!'))
                    {
                        reasons.push(
                            format!("STATIC_FORBIDDEN_TOKEN: '{raw}' (matched '{seg}')").into(),
                        );
                    }
                }
                if has_empty_seg {
                    reasons.push(
                        format!("STATIC_MALFORMED_IDENT: empty segment in identifier '{raw}'")
                            .into(),
                    );
                } else if !raw.contains('.') {
                    let clean_raw = raw.trim_end_matches('!');
                    if COMMAND_ONLY_FORBIDDEN_KEYWORDS.contains(&clean_raw)
                        && !is_expression_or_binder_context(&tokens, idx, &delim_stack)
                    {
                        reasons.push(
                            format!(
                                "STATIC_FORBIDDEN_COMMAND: '{raw}' forbidden in command/ambiguous position"
                            )
                            .into(),
                        );
                    }
                }
                if TACTIC_KEYWORDS.contains(&raw.as_ref()) {
                    tactic_count = tactic_count.saturating_add(1);
                }
                if raw.as_ref() == "import" {
                    if !in_import_header {
                        reasons.push("STATIC_LATE_IMPORT: 'import' must appear in header".into());
                    }
                    if let Some(LexToken::Ident { raw: mod_name, .. }) = tokens.get(idx + 1) {
                        let mod_str = mod_name.as_ref();
                        if mod_str == "public" || mod_str == "all" {
                            reasons.push(
                                format!("STATIC_IMPORT_MODIFIER_BLOCK: 'import {mod_str}'").into(),
                            );
                        } else {
                            if !is_allowed_import(mod_str, tier) {
                                reasons.push(
                                    format!(
                                        "STATIC_IMPORT_DISALLOWED: '{mod_str}' not allowed in {tier:?}"
                                    )
                                    .into(),
                                );
                            }
                            imports.push(mod_str.into());
                        }
                        idx += 2;
                        continue;
                    } else {
                        reasons.push("STATIC_MALFORMED_IMPORT: missing module name".into());
                    }
                } else {
                    in_import_header = false;
                }

                if raw.as_ref() == "namespace" || raw.as_ref() == "section" {
                    if let Some(LexToken::Ident { raw: ns, .. }) = tokens.get(idx + 1) {
                        let ns_str = ns.as_ref();
                        if ns_str == "Spec" || ns_str.starts_with("Spec.") {
                            reasons.push(
                                format!("STATIC_NAMESPACE_SHADOW: '{raw} {ns_str}' shadows Spec")
                                    .into(),
                            );
                        } else if raw.as_ref() == "namespace" && ns_str == "CandidateProof" {
                            saw_namespace_candidate = true;
                        }
                    }
                }
                if raw.as_ref() == "end" {
                    if let Some(LexToken::Ident { raw: ns, .. }) = tokens.get(idx + 1) {
                        if ns.as_ref() == "CandidateProof" {
                            saw_end_candidate = true;
                        }
                    }
                }
                if matches!(raw.as_ref(), "theorem" | "def" | "lemma" | "abbrev") {
                    if let Some(LexToken::Ident { raw: dname, .. }) = tokens.get(idx + 1) {
                        if dname.as_ref() == "solution"
                            || dname.as_ref() == "CandidateProof.solution"
                        {
                            saw_solution_decl = true;
                        }
                    }
                }
                idx += 1;
            }
            LexToken::Symbol(c) => {
                if let Some(closer) = matching_closer(*c) {
                    if delim_stack.len() >= MAX_DELIM_DEPTH {
                        reasons.push(
                            format!(
                                "STATIC_DELIM_DEPTH_EXCEEDED: delimiter nesting exceeds {MAX_DELIM_DEPTH}"
                            )
                            .into(),
                        );
                        break;
                    }
                    delim_stack.push(closer);
                } else if matches!(c, ')' | '}' | ']' | '⟩') && delim_stack.pop() != Some(*c) {
                    saw_unbalanced_delim = true;
                    delim_stack.clear();
                }
                idx += 1;
            }
            LexToken::Number(_) => idx += 1,
        }
    }
    if saw_unbalanced_delim || !delim_stack.is_empty() {
        reasons.push("STATIC_UNBALANCED_DELIM: unbalanced or mismatched delimiter".into());
    }

    if !imports.iter().any(|m| m.as_ref() == "Spec") {
        reasons.push("STATIC_MISSING_SPEC_IMPORT: candidate must 'import Spec'".into());
    }
    if !saw_namespace_candidate || !saw_end_candidate {
        reasons.push(
            "STATIC_MISSING_NAMESPACE: candidate must declare 'namespace CandidateProof ... end CandidateProof'"
                .into(),
        );
    }
    if !saw_solution_decl {
        reasons.push("STATIC_MISSING_SOLUTION: candidate must declare 'theorem solution'".into());
    }

    StaticScanReport {
        passed: reasons.is_empty(),
        reasons: reasons.into_boxed_slice(),
        imports: imports.into_boxed_slice(),
        tactic_count,
        token_count: tokens.len() as u32,
        witness_json_line: witness_json,
        extracted_witness_list: extracted_witness,
    }
}
