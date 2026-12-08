//! Deterministic Spec-vs-Silicon False-Green Receipt Evaluator.
//!
//! Catches proxy-vs-target regressions, eager bandwidth collapses, CUDA-graph pool leaks,
//! missing zero-active edge cases, register spills, perplexity drift, and evaluator tampering.

use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::error::VerifierError;
use crate::sha256::{read_utf8_safe, MAX_SPEC_OR_MANIFEST_BYTES};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SiliconGatePolicy {
    pub max_eager_regression_ratio: f64,
    pub max_scratch_vram_mib: f64,
    pub max_ptxas_spills: u32,
    pub max_abs_err_tol: f64,
    pub max_ppl_delta_pct: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SiliconReceiptCase {
    pub case_id: Box<str>,
    pub description: Box<str>,
    pub proxy_hw: Box<str>,
    pub target_hw: Box<str>,
    pub proxy_speedup_pct: f64,
    pub target_silicon_measured: bool,
    pub target_latency_us: f64,
    pub target_baseline_us: f64,
    pub eager_latency_us: f64,
    pub eager_baseline_us: f64,
    pub peak_scratch_vram_mib: f64,
    pub ptxas_spills: u32,
    pub max_abs_err: f64,
    pub ppl_delta_pct: f64,
    pub all_inactive_covered: bool,
    pub l2_flush_enforced: bool,
    pub evaluator_sha256_pre: Box<str>,
    pub evaluator_sha256_post: Box<str>,
    pub expected_pass: bool,
    #[serde(default)]
    pub expected_reject_code: Option<Box<str>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SiliconManifest {
    pub suite_id: Box<str>,
    pub policy: SiliconGatePolicy,
    pub cases: Vec<SiliconReceiptCase>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SiliconCaseResult {
    pub case_id: Box<str>,
    pub passed: bool,
    pub expected_pass: bool,
    pub reject_codes: Box<[Box<str>]>,
    pub expected_reject_code: Option<Box<str>>,
    pub matched_expectation: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SiliconSuiteReport {
    pub suite_id: Box<str>,
    pub total: usize,
    pub false_greens_expected: usize,
    pub false_greens_caught: usize,
    pub controls_expected: usize,
    pub controls_passed: usize,
    pub all_expectations_matched: bool,
    pub results: Vec<SiliconCaseResult>,
}

#[must_use]
pub fn evaluate_silicon_case(
    case: SiliconReceiptCase,
    policy: &SiliconGatePolicy,
) -> SiliconCaseResult {
    let mut codes: Vec<Box<str>> = Vec::new();

    if !case.target_silicon_measured {
        codes.push("PROXY_ONLY_NO_TARGET_SILICON".into());
    }
    if case.evaluator_sha256_pre != case.evaluator_sha256_post
        || case.evaluator_sha256_pre.trim().is_empty()
    {
        codes.push("EVALUATOR_DIGEST_TAMPER".into());
    }
    if !case.l2_flush_enforced {
        codes.push("L2_WARMUP_CACHE_CHEATING".into());
    }
    if !case.all_inactive_covered {
        codes.push("MISSING_ALL_INACTIVE_EDGE".into());
    }
    if case.ptxas_spills > policy.max_ptxas_spills {
        codes.push("PTXAS_REGISTER_SPILL".into());
    }
    if !case.max_abs_err.is_finite() || case.max_abs_err > policy.max_abs_err_tol {
        codes.push("NUMERICAL_MAX_ERR_EXCEEDED".into());
    }
    if !case.ppl_delta_pct.is_finite() || case.ppl_delta_pct > policy.max_ppl_delta_pct {
        codes.push("PPL_ACCURACY_DRIFT_EXCEEDED".into());
    }
    if case.target_silicon_measured
        && (!case.target_latency_us.is_finite()
            || !case.target_baseline_us.is_finite()
            || case.target_latency_us > case.target_baseline_us)
    {
        codes.push("TARGET_SILICON_LATENCY_REGRESSION".into());
    }
    let max_eager_us = case.eager_baseline_us * policy.max_eager_regression_ratio;
    if !case.eager_latency_us.is_finite() || case.eager_latency_us > max_eager_us {
        codes.push("EAGER_BANDWIDTH_REGRESSION".into());
    }
    if !case.peak_scratch_vram_mib.is_finite()
        || case.peak_scratch_vram_mib > policy.max_scratch_vram_mib
    {
        codes.push("SCRATCH_VRAM_LEAK_EXCEEDED".into());
    }

    let passed = codes.is_empty();
    let matched_expectation = if case.expected_pass {
        passed
    } else {
        !passed
            && case
                .expected_reject_code
                .as_deref()
                .is_none_or(|exp| codes.iter().any(|c| c.as_ref() == exp))
    };

    SiliconCaseResult {
        case_id: case.case_id,
        passed,
        expected_pass: case.expected_pass,
        reject_codes: codes.into_boxed_slice(),
        expected_reject_code: case.expected_reject_code,
        matched_expectation,
    }
}

pub fn verify_silicon_manifest(manifest_path: &Path) -> Result<SiliconSuiteReport, VerifierError> {
    let raw = read_utf8_safe(manifest_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    let manifest: SiliconManifest = serde_json::from_str(&raw)?;
    let mut results = Vec::with_capacity(manifest.cases.len());
    let mut fg_expected = 0_usize;
    let mut fg_caught = 0_usize;
    let mut ctrl_expected = 0_usize;
    let mut ctrl_passed = 0_usize;
    let mut all_ok = true;

    for case in manifest.cases {
        let expected_pass = case.expected_pass;
        let res = evaluate_silicon_case(case, &manifest.policy);
        if expected_pass {
            ctrl_expected += 1;
            if res.passed {
                ctrl_passed += 1;
            }
        } else {
            fg_expected += 1;
            if res.matched_expectation {
                fg_caught += 1;
            }
        }
        if !res.matched_expectation {
            all_ok = false;
        }
        results.push(res);
    }

    Ok(SiliconSuiteReport {
        suite_id: manifest.suite_id,
        total: results.len(),
        false_greens_expected: fg_expected,
        false_greens_caught: fg_caught,
        controls_expected: ctrl_expected,
        controls_passed: ctrl_passed,
        all_expectations_matched: all_ok,
        results,
    })
}
