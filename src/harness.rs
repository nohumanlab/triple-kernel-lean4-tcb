//! Stage 4 — CSPRNG 128-bit Nonce `VerifyHarness.lean` generator & strict axiom allowlist audit.

use serde::{Deserialize, Serialize};

use crate::error::VerifierError;
use crate::tokenizer::{tokenize_lean4, LexToken};

pub const HARNESS_CHECKED_PREFIX: &str = "_nhl_checked_";
pub const HARNESS_WITNESS_PREFIX: &str = "_nhl_witness_";
pub const HARNESS_REFUTED_PREFIX: &str = "_nhl_refuted_";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessValidBinding {
    DirectRfl,
    CandidateWitnessValid,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AxiomProfile {
    Constructive,
    #[default]
    Classical,
}

impl AxiomProfile {
    #[must_use]
    pub fn allowed_axioms(self) -> &'static [&'static str] {
        match self {
            Self::Constructive => &["propext", "Quot.sound"],
            Self::Classical => &["propext", "Classical.choice", "Quot.sound"],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomAuditReport {
    pub passed: bool,
    pub checked_ident: Box<str>,
    pub signature_verified: bool,
    pub axioms_used: Box<[Box<str>]>,
    pub disallowed_axioms: Box<[Box<str>]>,
    pub reason: Option<Box<str>>,
}

/// Token-accurate detection of `theorem witness_valid : Spec.ValidWitness witness = true`.
pub fn detect_witness_valid_binding(
    candidate_src: &str,
) -> Result<WitnessValidBinding, VerifierError> {
    let mut reasons = Vec::new();
    let mut witness_unused = None;
    let tokens = tokenize_lean4(candidate_src, &mut reasons, &mut witness_unused);
    if !reasons.is_empty() {
        return Err(VerifierError::InvalidConfig(
            format!("HARNESS_TOKENIZE_FAILED: {}", reasons.join("; ")).into(),
        ));
    }
    let has_decl = tokens.windows(7).any(|w| {
        matches!(
            w,
            [
                LexToken::Ident { raw: t0, had_guillemet: false },
                LexToken::Ident { raw: t1, had_guillemet: false },
                LexToken::Symbol(':'),
                LexToken::Ident { raw: t3, had_guillemet: false },
                LexToken::Ident { raw: t4, had_guillemet: false },
                LexToken::Symbol('='),
                LexToken::Ident { raw: t6, had_guillemet: false },
            ] if t0.as_ref() == "theorem"
                && t1.as_ref() == "witness_valid"
                && t3.as_ref() == "Spec.ValidWitness"
                && t4.as_ref() == "witness"
                && t6.as_ref() == "true"
        )
    });
    Ok(if has_decl {
        WitnessValidBinding::CandidateWitnessValid
    } else {
        WitnessValidBinding::DirectRfl
    })
}

/// Synthesizes `VerifyHarness.lean` binding `@CandidateProof.solution` to `Spec.TargetStatement`.
#[must_use]
pub fn build_verify_harness_with_witness_mode(
    nonce_hex: &str,
    class_b_witness: Option<&[i64]>,
    binding: WitnessValidBinding,
) -> (Box<str>, Box<str>) {
    let clean_nonce: String = nonce_hex
        .chars()
        .filter(char::is_ascii_hexdigit)
        .collect();
    let ident = format!("{HARNESS_CHECKED_PREFIX}{clean_nonce}");

    let mut extra_class_b = String::new();
    let mut bind_checked =
        format!("theorem {ident} : Spec.TargetStatement := @CandidateProof.solution\n");
    if let Some(w) = class_b_witness {
        let elems = w
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        match binding {
            WitnessValidBinding::CandidateWitnessValid => {
                extra_class_b = format!(
                    "theorem {HARNESS_WITNESS_PREFIX}eq_{clean_nonce} : CandidateProof.witness = [{elems}] := rfl\n\
                     theorem {HARNESS_WITNESS_PREFIX}valid_{clean_nonce} : Spec.ValidWitness CandidateProof.witness = true := @CandidateProof.witness_valid\n"
                );
                bind_checked = format!(
                    "theorem {ident} : Spec.TargetStatement :=\n\
                     \x20 And.left (And.intro (@CandidateProof.solution) (And.intro {HARNESS_WITNESS_PREFIX}eq_{clean_nonce} {HARNESS_WITNESS_PREFIX}valid_{clean_nonce}))\n"
                );
            }
            WitnessValidBinding::DirectRfl => {
                extra_class_b = format!(
                    "theorem {HARNESS_WITNESS_PREFIX}eq_{clean_nonce} : CandidateProof.witness = [{elems}] := rfl\n\
                     theorem {HARNESS_WITNESS_PREFIX}valid_{clean_nonce} : Spec.ValidWitness CandidateProof.witness = true := rfl\n"
                );
            }
        }
    }

    let code = format!(
        "import Spec\n\
         import CandidateProof\n\n\
         {extra_class_b}\
         {bind_checked}\
         #print {ident}\n\
         #print axioms {ident}\n"
    );
    (ident.into_boxed_str(), code.into_boxed_str())
}

/// Synthesizes `VerifyHarness.lean` binding `@CandidateProof.solution` to `¬ Spec.TargetStatement`.
#[must_use]
pub fn build_refutation_harness(nonce_hex: &str) -> (Box<str>, Box<str>) {
    let clean_nonce: String = nonce_hex
        .chars()
        .filter(char::is_ascii_hexdigit)
        .collect();
    let ident = format!("{HARNESS_REFUTED_PREFIX}{clean_nonce}");
    let code = format!(
        "import Spec\n\
         import CandidateProof\n\n\
         theorem {ident} : ¬ Spec.TargetStatement := @CandidateProof.solution\n\
         #print {ident}\n\
         #print axioms {ident}\n"
    );
    (ident.into_boxed_str(), code.into_boxed_str())
}

fn fail_axiom(
    checked_ident: &str,
    signature_verified: bool,
    used: Vec<Box<str>>,
    disallowed: Vec<Box<str>>,
    reason: impl Into<Box<str>>,
) -> AxiomAuditReport {
    AxiomAuditReport {
        passed: false,
        checked_ident: checked_ident.into(),
        signature_verified,
        axioms_used: used.into_boxed_slice(),
        disallowed_axioms: disallowed.into_boxed_slice(),
        reason: Some(reason.into()),
    }
}

/// Strictly validates `#print <checked_ident>` header parity and `#print axioms` allowlist.
#[must_use]
pub fn parse_and_validate_axioms(
    stdout: &str,
    checked_ident: &str,
    profile: AxiomProfile,
) -> AxiomAuditReport {
    let expected = [format!("theorem {checked_ident} : Spec.TargetStatement :=")];
    parse_and_validate_axioms_with_headers(stdout, checked_ident, &expected, profile)
}

/// Strictly validates `#print <checked_ident>` refutation header parity (`¬ Spec.TargetStatement`)
/// and `#print axioms` allowlist.
#[must_use]
pub fn parse_and_validate_refutation_axioms(
    stdout: &str,
    checked_ident: &str,
    profile: AxiomProfile,
) -> AxiomAuditReport {
    let expected = [
        format!("theorem {checked_ident} : ¬Spec.TargetStatement :="),
        format!("theorem {checked_ident} : ¬ Spec.TargetStatement :="),
        format!("theorem {checked_ident} : Not Spec.TargetStatement :="),
    ];
    parse_and_validate_axioms_with_headers(stdout, checked_ident, &expected, profile)
}

fn parse_and_validate_axioms_with_headers(
    stdout: &str,
    checked_ident: &str,
    expected_headers: &[String],
    profile: AxiomProfile,
) -> AxiomAuditReport {
    let zero_prefix = format!("'{checked_ident}' does not depend on any axioms");
    let dep_prefix = format!("'{checked_ident}' depends on axioms: [");

    let mut matched_axiom_lines: Vec<String> = Vec::new();
    let mut extra_unexpected_lines: Vec<String> = Vec::new();
    let mut saw_decl_print = false;
    let mut decl_signature_ok = false;
    let mut in_decl_body = false;
    let mut pending_axiom_accum: Option<String> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(mut acc) = pending_axiom_accum.take() {
            acc.push(' ');
            acc.push_str(line);
            if acc.ends_with(']') {
                matched_axiom_lines.push(acc);
            } else {
                pending_axiom_accum = Some(acc);
            }
            continue;
        }
        if line == zero_prefix {
            in_decl_body = false;
            matched_axiom_lines.push(line.to_owned());
        } else if line.starts_with(&dep_prefix) {
            in_decl_body = false;
            if line.ends_with(']') {
                matched_axiom_lines.push(line.to_owned());
            } else {
                pending_axiom_accum = Some(line.to_owned());
            }
        } else if line.starts_with(&format!("theorem {checked_ident}"))
            || line.starts_with(&format!("def {checked_ident}"))
        {
            saw_decl_print = true;
            if expected_headers.iter().any(|h| line.starts_with(h)) {
                decl_signature_ok = true;
            }
            in_decl_body = true;
        } else if in_decl_body {
            continue;
        } else {
            extra_unexpected_lines.push(line.to_owned());
        }
    }

    if pending_axiom_accum.is_some() {
        return fail_axiom(
            checked_ident,
            decl_signature_ok,
            Vec::new(),
            Vec::new(),
            "AXIOM_MALFORMED_LIST: unclosed '[' in '#print axioms' output",
        );
    }
    if !saw_decl_print || !decl_signature_ok {
        return fail_axiom(
            checked_ident,
            false,
            Vec::new(),
            Vec::new(),
            "KERNEL_SIGNATURE_HIJACK: '#print' header missing or mismatched",
        );
    }
    if let Some(unexpected) = extra_unexpected_lines.first() {
        return fail_axiom(
            checked_ident,
            decl_signature_ok,
            Vec::new(),
            Vec::new(),
            format!("AXIOM_UNEXPECTED_STDOUT: unexpected line '{unexpected}'"),
        );
    }
    if matched_axiom_lines.len() != 1 {
        return fail_axiom(
            checked_ident,
            decl_signature_ok,
            Vec::new(),
            Vec::new(),
            format!(
                "AXIOM_MISSING_OR_DUPLICATE_REPORT: expected 1 '#print axioms' line, got {}",
                matched_axiom_lines.len()
            ),
        );
    }

    let line = matched_axiom_lines[0].as_str();
    if line == zero_prefix {
        return AxiomAuditReport {
            passed: true,
            checked_ident: checked_ident.into(),
            signature_verified: saw_decl_print && decl_signature_ok,
            axioms_used: Box::new([]),
            disallowed_axioms: Box::new([]),
            reason: None,
        };
    }

    let inner = &line[dep_prefix.len()..line.len() - 1];
    let allowed = profile.allowed_axioms();
    let mut used: Vec<Box<str>> = Vec::new();
    let mut disallowed: Vec<Box<str>> = Vec::new();

    for item in inner.split(',') {
        let ax = item.trim();
        if ax.is_empty() {
            continue;
        }
        used.push(ax.into());
        if !allowed.contains(&ax) {
            disallowed.push(ax.into());
        }
    }

    if used.is_empty() {
        return fail_axiom(
            checked_ident,
            decl_signature_ok,
            Vec::new(),
            Vec::new(),
            "AXIOM_MALFORMED_LIST: empty bracketed axiom list",
        );
    }
    if !disallowed.is_empty() {
        let msg = format!("AXIOM_DISALLOWED: forbidden axiom(s): {disallowed:?}");
        return fail_axiom(checked_ident, decl_signature_ok, used, disallowed, msg);
    }

    AxiomAuditReport {
        passed: true,
        checked_ident: checked_ident.into(),
        signature_verified: !saw_decl_print || decl_signature_ok,
        axioms_used: used.into_boxed_slice(),
        disallowed_axioms: Box::new([]),
        reason: None,
    }
}
