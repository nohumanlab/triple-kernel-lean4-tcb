//! CS-SYNAPSE × Triple-Kernel TCB Brick Capsule Compiler (`cswrld.synapse_brick.v1`).
//!
//! Enforces `ADR-0104` Evidence Tier separation (`sim_projection` vs `real_silicon`),
//! FrozenSpan comment/whitespace-normalized AST/token hashing, DLP + `O_NOFOLLOW` I/O,
//! and fail-closed proof verification (`structural_only`, `lean_zero_trust`, or
//! `triple_kernel_verified`).

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::dlp::scan_dlp_markers;
use crate::error::VerifierError;
pub use crate::frozen_span::compute_frozen_span_digest;
use crate::lexer::scan_candidate_proof;
use crate::runner::{verify_candidate, VerifierConfig};
use crate::sha256::{
    read_bytes_safe, read_utf8_safe, sha256_hex, write_bytes_atomic_safe, MAX_CANDIDATE_BYTES,
    MAX_SPEC_OR_MANIFEST_BYTES,
};

pub const BRICK_SCHEMA_ID: &str = "cswrld.synapse_brick.v1";
pub const MAX_KERNEL_BYTES: u64 = 16 * 1024 * 1024;
pub const MAX_RECEIPT_BYTES: u64 = 1024 * 1024;
pub const CAPSULE_FILE_MODE: u32 = 0o644;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofGateMode {
    StructuralOnly,
    LeanZeroTrust,
    TripleKernelVerified,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceTier {
    SimProjection,
    RealSilicon,
}

#[derive(Debug, Clone)]
pub struct CompileBrickRequest {
    pub problem_id: Box<str>,
    pub spec_path: PathBuf,
    pub candidate_path: PathBuf,
    pub kernel_path: PathBuf,
    pub silicon_receipt_path: Option<PathBuf>,
    pub out_path: PathBuf,
    pub verifier_cfg: VerifierConfig,
    pub structural_only: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VerifiedSiliconReceipt {
    pub device_name: Box<str>,
    pub spent_usd: f64,
    pub all_checks_passed: bool,
    pub artifact_sha256: Box<str>,
    pub receipt_sha256: Box<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BrickDigests {
    pub spec_sha256: Box<str>,
    pub candidate_sha256: Box<str>,
    pub kernel_raw_sha256: Box<str>,
    pub kernel_frozen_span_sha256: Box<str>,
    pub kernel_frozen_token_count: u64,
    pub kernel_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SynapseBrickCapsule {
    pub schema: Box<str>,
    pub auto_deploy: bool,
    pub problem_id: Box<str>,
    pub proof_gate_mode: ProofGateMode,
    pub triple_kernel_verified: bool,
    pub evidence_tier: EvidenceTier,
    pub digests: BrickDigests,
    pub static_gate_passed: bool,
    pub lean_zero_trust_passed: bool,
    pub silicon_receipt: Option<VerifiedSiliconReceipt>,
    pub capsule_sha256: Box<str>,
}

#[derive(Serialize)]
struct CapsuleHashView<'a> {
    schema: &'a str,
    auto_deploy: bool,
    problem_id: &'a str,
    proof_gate_mode: ProofGateMode,
    triple_kernel_verified: bool,
    evidence_tier: EvidenceTier,
    digests: &'a BrickDigests,
    static_gate_passed: bool,
    lean_zero_trust_passed: bool,
    silicon_receipt: Option<&'a VerifiedSiliconReceipt>,
    capsule_sha256: &'a str,
}

/// Computes the deterministic SHA-256 over `capsule` with `capsule_sha256` cleared.
pub fn compute_capsule_sha256(capsule: &SynapseBrickCapsule) -> Result<Box<str>, VerifierError> {
    let view = CapsuleHashView {
        schema: &capsule.schema,
        auto_deploy: capsule.auto_deploy,
        problem_id: &capsule.problem_id,
        proof_gate_mode: capsule.proof_gate_mode,
        triple_kernel_verified: capsule.triple_kernel_verified,
        evidence_tier: capsule.evidence_tier,
        digests: &capsule.digests,
        static_gate_passed: capsule.static_gate_passed,
        lean_zero_trust_passed: capsule.lean_zero_trust_passed,
        silicon_receipt: capsule.silicon_receipt.as_ref(),
        capsule_sha256: "",
    };
    let canonical = serde_json::to_vec(&view)?;
    Ok(sha256_hex(&canonical))
}

fn validate_silicon_receipt(
    receipt_path: &Path,
    expected_kernel_sha256: &str,
    extra_markers: &[Box<str>],
) -> Result<VerifiedSiliconReceipt, VerifierError> {
    let raw = read_utf8_safe(receipt_path, MAX_RECEIPT_BYTES)?;
    if let Err(dlp_err) = scan_dlp_markers("silicon_receipt", &raw, extra_markers) {
        return Err(VerifierError::PreflightFailed(dlp_err));
    }
    let val: Value = serde_json::from_str(&raw)?;
    let obj = val.as_object().ok_or_else(|| {
        VerifierError::PreflightFailed("SILICON_RECEIPT_NOT_OBJECT: expected JSON object".into())
    })?;

    let device_name = obj
        .get("device_name")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            VerifierError::PreflightFailed(
                "SILICON_RECEIPT_MISSING_DEVICE_NAME: non-empty string required".into(),
            )
        })?;
    let spent_usd = obj
        .get("spent_usd")
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite() && *v >= 0.0)
        .ok_or_else(|| {
            VerifierError::PreflightFailed(
                "SILICON_RECEIPT_INVALID_SPENT_USD: finite number >= 0.0 required".into(),
            )
        })?;
    let all_checks_passed = obj
        .get("all_checks_passed")
        .and_then(Value::as_bool)
        .filter(|&ok| ok)
        .ok_or_else(|| {
            VerifierError::PreflightFailed(
                "SILICON_RECEIPT_CHECKS_FAILED: all_checks_passed must be true".into(),
            )
        })?;
    let artifact_sha = obj
        .get("artifact_sha256")
        .and_then(Value::as_str)
        .map(str::trim)
        .ok_or_else(|| {
            VerifierError::PreflightFailed(
                "SILICON_RECEIPT_MISSING_SHA256: artifact_sha256 required".into(),
            )
        })?;
    if artifact_sha.len() != 64 || !artifact_sha.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(VerifierError::PreflightFailed(
            "SILICON_RECEIPT_INVALID_SHA256: artifact_sha256 must be 64 hex chars".into(),
        ));
    }
    if !artifact_sha.eq_ignore_ascii_case(expected_kernel_sha256) {
        return Err(VerifierError::PreflightFailed(
            "SILICON_RECEIPT_SHA256_MISMATCH: receipt artifact_sha256 does not match kernel".into(),
        ));
    }

    Ok(VerifiedSiliconReceipt {
        device_name: device_name.into(),
        spent_usd,
        all_checks_passed,
        artifact_sha256: artifact_sha.to_ascii_lowercase().into_boxed_str(),
        receipt_sha256: sha256_hex(raw.as_bytes()),
    })
}

/// Compiles, verifies, and atomically seals a `cswrld.synapse_brick.v1` JSON capsule.
pub fn compile_brick(req: &CompileBrickRequest) -> Result<SynapseBrickCapsule, VerifierError> {
    let multi_kernel_enabled =
        req.verifier_cfg.enable_triple_kernel || req.verifier_cfg.enable_quad_kernel;
    if req.structural_only && multi_kernel_enabled {
        return Err(VerifierError::InvalidConfig(
            "FORBIDDEN_MODE_COMBINATION: --structural-only cannot be combined with --triple-kernel or --quad-kernel"
                .into(),
        ));
    }

    let extra = &req.verifier_cfg.extra_forbidden_markers;
    let spec_src = read_utf8_safe(&req.spec_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    if spec_src.trim().is_empty() {
        return Err(VerifierError::PreflightFailed(
            "EMPTY_SPEC: spec file is empty".into(),
        ));
    }
    if let Err(dlp_err) = scan_dlp_markers("spec", &spec_src, extra) {
        return Err(VerifierError::PreflightFailed(dlp_err));
    }

    let cand_src = read_utf8_safe(&req.candidate_path, MAX_CANDIDATE_BYTES)?;
    if let Err(dlp_err) = scan_dlp_markers("candidate_proof", &cand_src, extra) {
        return Err(VerifierError::PreflightFailed(dlp_err));
    }

    let kernel_bytes = read_bytes_safe(&req.kernel_path, MAX_KERNEL_BYTES)?;
    if kernel_bytes.is_empty() {
        return Err(VerifierError::PreflightFailed(
            "EMPTY_KERNEL: kernel file is empty".into(),
        ));
    }
    let kernel_text = String::from_utf8_lossy(&kernel_bytes);
    if let Err(dlp_err) = scan_dlp_markers("kernel", &kernel_text, extra) {
        return Err(VerifierError::PreflightFailed(dlp_err));
    }

    let spec_sha256 = sha256_hex(spec_src.as_bytes());
    let candidate_sha256 = sha256_hex(cand_src.as_bytes());
    let kernel_raw_sha256 = sha256_hex(&kernel_bytes);
    let (kernel_frozen_span_sha256, kernel_frozen_token_count) =
        compute_frozen_span_digest(&req.kernel_path, &kernel_bytes);

    let (proof_gate_mode, static_gate_passed, lean_zero_trust_passed) = if req.structural_only {
        let static_rep = scan_candidate_proof(&cand_src, req.verifier_cfg.tier, extra);
        if !static_rep.passed {
            let joined = static_rep
                .reasons
                .iter()
                .map(AsRef::as_ref)
                .collect::<Vec<_>>()
                .join("; ");
            return Err(VerifierError::PreflightFailed(
                format!("STRUCTURAL_GATE_REJECT: {joined}").into(),
            ));
        }
        (ProofGateMode::StructuralOnly, true, false)
    } else {
        let rep = verify_candidate(
            &req.problem_id,
            &req.spec_path,
            &req.candidate_path,
            &req.verifier_cfg,
            None,
        )?;
        if !rep.passed {
            let stage = rep.stage_failed.as_deref().unwrap_or("unknown");
            return Err(VerifierError::PreflightFailed(
                format!(
                    "PROOF_VERIFY_FAILED({stage}:{}): {}",
                    rep.error_sig, rep.sanitized_diagnostics
                )
                .into(),
            ));
        }
        if rep.spec_sha256 != spec_sha256 || rep.candidate_sha256 != candidate_sha256 {
            return Err(VerifierError::ImmutableViolation(
                "spec or candidate digest drifted during proof verification".into(),
            ));
        }
        let mode = if multi_kernel_enabled {
            if !rep.triple_kernel_report.as_ref().is_some_and(|tk| tk.passed) {
                return Err(VerifierError::PreflightFailed(
                    "TRIPLE_KERNEL_REQUIRED: multi-kernel report missing or failed".into(),
                ));
            }
            ProofGateMode::TripleKernelVerified
        } else {
            ProofGateMode::LeanZeroTrust
        };
        (mode, rep.static_report.passed, rep.zero_trust_replay_passed)
    };

    let (evidence_tier, silicon_receipt) = match &req.silicon_receipt_path {
        None => (EvidenceTier::SimProjection, None),
        Some(receipt_path) => {
            let verified = validate_silicon_receipt(receipt_path, &kernel_raw_sha256, extra)?;
            (EvidenceTier::RealSilicon, Some(verified))
        }
    };

    let mut capsule = SynapseBrickCapsule {
        schema: BRICK_SCHEMA_ID.into(),
        auto_deploy: false,
        problem_id: req.problem_id.clone(),
        proof_gate_mode,
        triple_kernel_verified: proof_gate_mode == ProofGateMode::TripleKernelVerified,
        evidence_tier,
        digests: BrickDigests {
            spec_sha256,
            candidate_sha256,
            kernel_raw_sha256,
            kernel_frozen_span_sha256,
            kernel_frozen_token_count,
            kernel_bytes: kernel_bytes.len() as u64,
        },
        static_gate_passed,
        lean_zero_trust_passed,
        silicon_receipt,
        capsule_sha256: "".into(),
    };
    capsule.capsule_sha256 = compute_capsule_sha256(&capsule)?;

    let mut json = serde_json::to_string_pretty(&capsule)?;
    json.push('\n');
    write_bytes_atomic_safe(&req.out_path, json.as_bytes(), CAPSULE_FILE_MODE)?;
    Ok(capsule)
}
