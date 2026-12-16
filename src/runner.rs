//! Orchestrator for Stages 0..5b, Public Bank suites, and Red-Team exploit suites.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::error::VerifierError;
use crate::falsifier::{run_falsifier, BoundCheckSpec, FalsifierReport};
use crate::harness::{
    build_refutation_harness, build_verify_harness_with_witness_mode, detect_witness_valid_binding,
    parse_and_validate_axioms, parse_and_validate_refutation_axioms, AxiomAuditReport,
    AxiomProfile, EXPECTED_TARGET_TYPE_CONST,
};
use crate::lexer::{scan_candidate_proof, StaticScanReport, ToolchainTier};
use crate::sandbox::{
    base_lean_flags, resolve_lean_binary, run_sandboxed_lean, sanitize_diagnostics,
    validate_lean_paths, SandboxIsolation, SandboxPolicy, ScratchDirGuard, DEFAULT_LEAN_MEM_MB,
    DEFAULT_MAX_HEARTBEATS, DEFAULT_MAX_REC_DEPTH, DEFAULT_RLIMIT_AS_BYTES,
    DEFAULT_RLIMIT_FSIZE_BYTES, DEFAULT_RLIMIT_NOFILE, DEFAULT_TIMEOUT_MS, DEFAULT_TOOLCHAIN_DIR,
};
use crate::sha256::{
    random_nonce_hex, read_utf8_safe, sha256_file_safe, sha256_hex, MAX_CANDIDATE_BYTES,
    MAX_SPEC_OR_MANIFEST_BYTES, MAX_TOOLCHAIN_BIN_BYTES,
};
use crate::triple_kernel::{
    run_triple_kernel_on_scratch, KernelPolicy, TripleKernelReport, ZeroTrustReplayStatus,
};

pub const MIN_JOBS: usize = 1;
pub const MAX_JOBS: usize = 16;

#[derive(Debug, Clone)]
pub struct VerifierConfig {
    pub lean_bin: Option<PathBuf>,
    pub leanexport_bin: Option<PathBuf>,
    pub conron_bin: Option<PathBuf>,
    pub nanoda_bin: Option<PathBuf>,
    pub conleche_bin: Option<PathBuf>,
    pub tier: ToolchainTier,
    pub axiom_profile: AxiomProfile,
    pub max_heartbeats: u64,
    pub max_rec_depth: u32,
    pub lean_mem_mb: u32,
    pub lean_threads: u32,
    pub jobs: usize,
    pub rlimit_as_bytes: u64,
    pub rlimit_fsize_bytes: u64,
    pub rlimit_nofile: u64,
    pub rlimit_nproc: Option<u64>,
    pub sandbox_isolation: SandboxIsolation,
    pub extra_ro_paths: Vec<PathBuf>,
    pub lean_paths: Vec<PathBuf>,
    pub timeout_ms: u64,
    pub require_zero_trust_replay: bool,
    pub enable_triple_kernel: bool,
    pub enable_quad_kernel: bool,
    pub kernel_policy: KernelPolicy,
    pub extra_forbidden_markers: Vec<Box<str>>,
}

impl Default for VerifierConfig {
    fn default() -> Self {
        Self {
            lean_bin: None,
            leanexport_bin: None,
            conron_bin: None,
            nanoda_bin: None,
            conleche_bin: None,
            tier: ToolchainTier::TierACore,
            axiom_profile: AxiomProfile::Constructive,
            max_heartbeats: DEFAULT_MAX_HEARTBEATS,
            max_rec_depth: DEFAULT_MAX_REC_DEPTH,
            lean_mem_mb: DEFAULT_LEAN_MEM_MB,
            lean_threads: 1,
            jobs: 1,
            rlimit_as_bytes: DEFAULT_RLIMIT_AS_BYTES,
            rlimit_fsize_bytes: DEFAULT_RLIMIT_FSIZE_BYTES,
            rlimit_nofile: DEFAULT_RLIMIT_NOFILE,
            rlimit_nproc: None,
            sandbox_isolation: SandboxIsolation::Auto,
            extra_ro_paths: Vec::new(),
            lean_paths: Vec::new(),
            timeout_ms: DEFAULT_TIMEOUT_MS,
            require_zero_trust_replay: true,
            enable_triple_kernel: false,
            enable_quad_kernel: false,
            kernel_policy: KernelPolicy::All,
            extra_forbidden_markers: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationReport {
    pub problem_id: Box<str>,
    pub passed: bool,
    pub stage_failed: Option<Box<str>>,
    pub error_sig: Box<str>,
    pub spec_sha256: Box<str>,
    pub candidate_sha256: Box<str>,
    pub immutable_intact_post_run: bool,
    pub static_report: StaticScanReport,
    pub falsifier_report: Option<FalsifierReport>,
    pub axiom_report: Option<AxiomAuditReport>,
    pub zero_trust_replay_passed: bool,
    pub triple_kernel_report: Option<TripleKernelReport>,
    pub sandbox_mode: Box<str>,
    pub sanitized_diagnostics: Box<str>,
    pub wall_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProblemEntry {
    pub problem_id: Box<str>,
    pub domain_tag: Box<str>,
    pub spec_rel_path: Box<str>,
    pub reference_proof_rel_path: Box<str>,
    #[serde(default)]
    pub axiom_profile: AxiomProfile,
    #[serde(default)]
    pub tier: ToolchainTier,
    #[serde(default)]
    pub class_b_bound: Option<BoundCheckSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuiteManifest {
    pub suite_id: Box<str>,
    #[serde(default = "default_toolchain")]
    pub lean_toolchain: Box<str>,
    pub problems: Vec<ProblemEntry>,
}

fn default_toolchain() -> Box<str> {
    DEFAULT_TOOLCHAIN_DIR.into()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuiteSummaryReport {
    pub suite_id: Box<str>,
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub all_passed: bool,
    pub total_wall_ms: u64,
    pub results: Vec<VerificationReport>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedteamExploitEntry {
    pub exploit_id: Box<str>,
    pub attack_vector: Box<str>,
    pub spec_rel_path: Box<str>,
    pub candidate_rel_path: Box<str>,
    pub expected_stage_prefix: Box<str>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedteamManifest {
    pub suite_id: Box<str>,
    pub exploits: Vec<RedteamExploitEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedteamCaseResult {
    pub exploit_id: Box<str>,
    pub blocked: bool,
    pub expected_stage_prefix: Box<str>,
    pub actual_stage_failed: Option<Box<str>>,
    pub error_sig: Box<str>,
    pub matched_expected_stage: bool,
    pub wall_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedteamSummaryReport {
    pub suite_id: Box<str>,
    pub total: usize,
    pub blocked: usize,
    pub matched_expected_stage: usize,
    pub all_intercepted: bool,
    pub total_wall_ms: u64,
    pub cases: Vec<RedteamCaseResult>,
}

#[derive(Debug, Clone, Copy)]
struct RunOverrides {
    tier: ToolchainTier,
    axiom_profile: AxiomProfile,
    max_heartbeats: u64,
    max_rec_depth: u32,
    timeout_ms: u64,
    enable_triple_kernel: bool,
    enable_quad_kernel: bool,
}

impl RunOverrides {
    fn from_cfg(cfg: &VerifierConfig) -> Self {
        Self {
            tier: cfg.tier,
            axiom_profile: cfg.axiom_profile,
            max_heartbeats: cfg.max_heartbeats,
            max_rec_depth: cfg.max_rec_depth,
            timeout_ms: cfg.timeout_ms,
            enable_triple_kernel: cfg.enable_triple_kernel,
            enable_quad_kernel: cfg.enable_quad_kernel,
        }
    }
}

fn make_sandbox_policy(
    cfg: &VerifierConfig,
    ov: RunOverrides,
) -> Result<SandboxPolicy, VerifierError> {
    let lean_bin = resolve_lean_binary(cfg.lean_bin.as_deref())?;
    let _ = validate_lean_paths(&cfg.lean_paths)?;
    let effective_jobs = cfg.jobs.clamp(MIN_JOBS, MAX_JOBS);
    let policy = SandboxPolicy {
        lean_bin,
        max_heartbeats: ov.max_heartbeats,
        max_rec_depth: ov.max_rec_depth,
        lean_mem_mb: cfg.lean_mem_mb,
        lean_threads: cfg.lean_threads,
        serialize_workers: effective_jobs <= 1,
        rlimit_as_bytes: cfg.rlimit_as_bytes,
        rlimit_fsize_bytes: cfg.rlimit_fsize_bytes,
        rlimit_nofile: cfg.rlimit_nofile,
        rlimit_nproc: cfg.rlimit_nproc,
        sandbox_isolation: cfg.sandbox_isolation,
        extra_ro_paths: cfg.extra_ro_paths.clone(),
        lean_paths: cfg.lean_paths.clone(),
        leanexport_bin: cfg.leanexport_bin.clone(),
        conron_bin: cfg.conron_bin.clone(),
        nanoda_bin: cfg.nanoda_bin.clone(),
        conleche_bin: cfg.conleche_bin.clone(),
        enable_quad_kernel: ov.enable_quad_kernel,
        kernel_policy: cfg.kernel_policy,
        timeout_ms: ov.timeout_ms,
    };
    policy.validate_bounds()?;
    Ok(policy)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TargetPolarity {
    Direct,
    NegatedRefutation,
}

#[allow(clippy::too_many_arguments)]
fn fail_report(
    problem_id: &str,
    stage: &str,
    error_sig: &str,
    spec_sha: Box<str>,
    cand_sha: Box<str>,
    static_report: StaticScanReport,
    falsifier_report: Option<FalsifierReport>,
    axiom_report: Option<AxiomAuditReport>,
    zero_trust_replay_passed: bool,
    triple_kernel_report: Option<TripleKernelReport>,
    sandbox_mode: &str,
    diag: Box<str>,
    t0: Instant,
) -> VerificationReport {
    VerificationReport {
        problem_id: problem_id.into(),
        passed: false,
        stage_failed: Some(stage.into()),
        error_sig: error_sig.into(),
        spec_sha256: spec_sha,
        candidate_sha256: cand_sha,
        immutable_intact_post_run: true,
        static_report,
        falsifier_report,
        axiom_report,
        zero_trust_replay_passed,
        triple_kernel_report,
        sandbox_mode: sandbox_mode.into(),
        sanitized_diagnostics: diag,
        wall_ms: t0.elapsed().as_millis() as u64,
    }
}

pub fn verify_candidate(
    problem_id: &str,
    spec_path: &Path,
    candidate_path: &Path,
    cfg: &VerifierConfig,
    class_b_bound: Option<&BoundCheckSpec>,
) -> Result<VerificationReport, VerifierError> {
    verify_candidate_inner(
        problem_id,
        spec_path,
        candidate_path,
        cfg,
        RunOverrides::from_cfg(cfg),
        class_b_bound,
        TargetPolarity::Direct,
    )
}

pub(crate) fn verify_refutation_inner(
    problem_id: &str,
    spec_path: &Path,
    refutation_path: &Path,
    cfg: &VerifierConfig,
) -> Result<VerificationReport, VerifierError> {
    let mut ov = RunOverrides::from_cfg(cfg);
    ov.axiom_profile = AxiomProfile::Constructive;
    ov.enable_triple_kernel = false;
    ov.enable_quad_kernel = false;
    verify_candidate_inner(
        problem_id,
        spec_path,
        refutation_path,
        cfg,
        ov,
        None,
        TargetPolarity::NegatedRefutation,
    )
}

fn verify_candidate_inner(
    problem_id: &str,
    spec_path: &Path,
    candidate_path: &Path,
    cfg: &VerifierConfig,
    ov: RunOverrides,
    class_b_bound: Option<&BoundCheckSpec>,
    polarity: TargetPolarity,
) -> Result<VerificationReport, VerifierError> {
    let t0 = Instant::now();
    let sandbox_mode = cfg.sandbox_isolation.mode_label();
    let spec_src = read_utf8_safe(spec_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    let spec_sha_pre = sha256_hex(spec_src.as_bytes());
    let candidate_src = read_utf8_safe(candidate_path, MAX_CANDIDATE_BYTES)?;
    let candidate_sha = sha256_hex(candidate_src.as_bytes());

    let static_report =
        scan_candidate_proof(&candidate_src, ov.tier, &cfg.extra_forbidden_markers);
    if !static_report.passed {
        let joined = static_report.reasons.iter().map(AsRef::as_ref).collect::<Vec<_>>().join("; ");
        return Ok(fail_report(problem_id, "stage1_static_gate", "STATIC_REJECT", spec_sha_pre, candidate_sha, static_report, None, None, false, None, sandbox_mode, joined.into_boxed_str(), t0));
    }

    let mut falsifier_report: Option<FalsifierReport> = None;
    if let Some(b_spec) = class_b_bound {
        let frep = run_falsifier(b_spec, static_report.witness_json_line.as_deref(), &candidate_src);
        if !frep.passed {
            let msg: Box<str> = frep.counterexample.as_deref().unwrap_or("FALSIFIER_REJECT").into();
            return Ok(fail_report(problem_id, "stage2_falsifier", "FALSIFIER_COUNTEREXAMPLE", spec_sha_pre, candidate_sha, static_report, Some(frep), None, false, None, sandbox_mode, msg, t0));
        }
        falsifier_report = Some(frep);
    }

    let policy = make_sandbox_policy(cfg, ov)?;
    let lean_bin_sha_pre = sha256_file_safe(&policy.lean_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let scratch = ScratchDirGuard::create_secure()?;
    let spec_dst = scratch.path.join("Spec.lean");
    let cand_dst = scratch.path.join("CandidateProof.lean");
    fs::write(&spec_dst, spec_src.as_bytes()).map_err(|source| VerifierError::Io { path: spec_dst, source })?;
    fs::write(&cand_dst, candidate_src.as_bytes()).map_err(|source| VerifierError::Io { path: cand_dst, source })?;

    let enable_multi_kernel = ov.enable_triple_kernel || ov.enable_quad_kernel;
    let use_trust_zero = cfg.require_zero_trust_replay
        || polarity == TargetPolarity::NegatedRefutation
        || enable_multi_kernel;

    let mut args_spec = base_lean_flags(&policy, &scratch.path, use_trust_zero);
    args_spec.extend(["-o".to_owned(), "Spec.olean".to_owned(), "Spec.lean".to_owned()]);
    let res_spec = run_sandboxed_lean(&policy, &scratch.path, &args_spec)?;
    if res_spec.timed_out || res_spec.exit_code != Some(0) {
        let diag = sanitize_diagnostics(&format!("{}\n{}", res_spec.stdout, res_spec.stderr), &scratch.path, &cfg.extra_forbidden_markers);
        let sig = if res_spec.timed_out { "SPEC_TIMEOUT" } else { "SPEC_COMPILE_ERROR" };
        return Ok(fail_report(problem_id, "stage3a_spec_compile", sig, spec_sha_pre, candidate_sha, static_report, falsifier_report, None, false, None, sandbox_mode, diag, t0));
    }

    let mut args_cand = base_lean_flags(&policy, &scratch.path, use_trust_zero);
    args_cand.extend(["-o".to_owned(), "CandidateProof.olean".to_owned(), "CandidateProof.lean".to_owned()]);
    let res_cand = run_sandboxed_lean(&policy, &scratch.path, &args_cand)?;
    if res_cand.timed_out || res_cand.exit_code != Some(0) {
        let combined = format!("{}\n{}", res_cand.stdout, res_cand.stderr);
        let sig = if res_cand.timed_out {
            "LEAN_TIMEOUT"
        } else if combined.contains("deterministic timeout") || combined.contains("heartbeats") {
            "LEAN_HEARTBEAT_LIMIT"
        } else if combined.contains("unsolved goals") {
            "LEAN_UNSOLVED_GOALS"
        } else if combined.contains("type mismatch") {
            "LEAN_TYPE_MISMATCH"
        } else {
            "LEAN_COMPILE_ERROR"
        };
        let diag = sanitize_diagnostics(&combined, &scratch.path, &cfg.extra_forbidden_markers);
        return Ok(fail_report(problem_id, "stage3b_candidate_compile", sig, spec_sha_pre, candidate_sha, static_report, falsifier_report, None, false, None, sandbox_mode, diag, t0));
    }

    let nonce = random_nonce_hex();
    let (checked_ident, harness_src) = match polarity {
        TargetPolarity::Direct => {
            let witness_slice = falsifier_report.as_ref().map(|f| f.verified_witness.as_ref());
            let binding = detect_witness_valid_binding(&candidate_src)?;
            build_verify_harness_with_witness_mode(&nonce, witness_slice, binding)
        }
        TargetPolarity::NegatedRefutation => build_refutation_harness(&nonce),
    };
    let harness_dst = scratch.path.join("VerifyHarness.lean");
    fs::write(&harness_dst, harness_src.as_bytes()).map_err(|source| VerifierError::Io { path: harness_dst, source })?;

    let mut args_h = base_lean_flags(&policy, &scratch.path, use_trust_zero);
    args_h.extend([
        "-o".to_owned(),
        "VerifyHarness.olean".to_owned(),
        "VerifyHarness.lean".to_owned(),
    ]);
    let res_h = run_sandboxed_lean(&policy, &scratch.path, &args_h)?;
    if res_h.timed_out || res_h.exit_code != Some(0) {
        let combined = format!("{}\n{}", res_h.stdout, res_h.stderr).replace(checked_ident.as_ref(), "<harness_checked>");
        let diag = sanitize_diagnostics(&combined, &scratch.path, &cfg.extra_forbidden_markers);
        let sig = if res_h.timed_out { "HARNESS_TIMEOUT" } else { "STATEMENT_SIGNATURE_MISMATCH" };
        return Ok(fail_report(problem_id, "stage4_type_parity_harness", sig, spec_sha_pre, candidate_sha, static_report, falsifier_report, None, false, None, sandbox_mode, diag, t0));
    }

    let axiom_report = match polarity {
        TargetPolarity::Direct => parse_and_validate_axioms(&res_h.stdout, &checked_ident, ov.axiom_profile),
        TargetPolarity::NegatedRefutation => {
            parse_and_validate_refutation_axioms(&res_h.stdout, &checked_ident, ov.axiom_profile)
        }
    };
    if !axiom_report.passed {
        let diag: Box<str> = axiom_report.reason.as_deref().unwrap_or("AXIOM_AUDIT_FAILED").into();
        return Ok(fail_report(problem_id, "stage4_axiom_audit", "AXIOM_DISALLOWED", spec_sha_pre, candidate_sha, static_report, falsifier_report, Some(axiom_report), false, None, sandbox_mode, diag, t0));
    }

    let mut olean_digests: Vec<(PathBuf, Box<str>)> = Vec::with_capacity(3);
    let mut all_oleans_nonempty = true;
    for name in ["Spec.olean", "CandidateProof.olean", "VerifyHarness.olean"] {
        let p = scratch.path.join(name);
        if fs::metadata(&p).map_or(0, |m| m.len()) == 0 {
            all_oleans_nonempty = false;
            break;
        }
        let sha = sha256_file_safe(&p, policy.rlimit_fsize_bytes)?;
        olean_digests.push((p, sha));
    }
    let zero_trust_passed = use_trust_zero
        && args_spec.iter().any(|a| a == "--trust=0")
        && args_cand.iter().any(|a| a == "--trust=0")
        && args_h.iter().any(|a| a == "--trust=0")
        && all_oleans_nonempty
        && olean_digests.len() == 3;
    if (cfg.require_zero_trust_replay || polarity == TargetPolarity::NegatedRefutation)
        && !zero_trust_passed
    {
        return Ok(fail_report(
            problem_id,
            "stage5_zero_trust_replay",
            "ZERO_TRUST_REPLAY_FAIL",
            spec_sha_pre,
            candidate_sha,
            static_report,
            falsifier_report,
            Some(axiom_report),
            false,
            None,
            sandbox_mode,
            "ZERO_TRUST_REPLAY_FAIL: --trust=0 single-pass artifact digest invariant unmet".into(),
            t0,
        ));
    }

    let mut triple_report: Option<TripleKernelReport> = None;
    if enable_multi_kernel {
        let zt_status = if zero_trust_passed {
            ZeroTrustReplayStatus::Verified
        } else {
            ZeroTrustReplayStatus::Unverified
        };
        let tk = run_triple_kernel_on_scratch(
            &scratch.path,
            "VerifyHarness",
            &checked_ident,
            EXPECTED_TARGET_TYPE_CONST,
            ov.axiom_profile,
            zt_status,
            &policy,
            &cfg.extra_forbidden_markers,
        )?;
        if !tk.passed {
            let diag: Box<str> = tk.reason.as_deref().unwrap_or("TRIPLE_KERNEL_REJECT").into();
            return Ok(fail_report(problem_id, "stage5b_triple_kernel", "TRIPLE_KERNEL_REJECT", spec_sha_pre, candidate_sha, static_report, falsifier_report, Some(axiom_report), zero_trust_passed, Some(tk), sandbox_mode, diag, t0));
        }
        triple_report = Some(tk);
    }

    for (p, pre_sha) in olean_digests {
        let post_sha = sha256_file_safe(&p, policy.rlimit_fsize_bytes)?;
        if pre_sha != post_sha {
            return Err(VerifierError::ImmutableViolation(
                format!("Compiled .olean artifact drifted during '{problem_id}'").into(),
            ));
        }
    }

    let spec_sha_post = sha256_file_safe(spec_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    let lean_bin_sha_post = sha256_file_safe(&policy.lean_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    if spec_sha_pre != spec_sha_post || lean_bin_sha_pre != lean_bin_sha_post {
        return Err(VerifierError::ImmutableViolation(
            format!("Immutable plane hash drift detected during '{problem_id}'").into(),
        ));
    }

    Ok(VerificationReport {
        problem_id: problem_id.into(),
        passed: true,
        stage_failed: None,
        error_sig: "".into(),
        spec_sha256: spec_sha_pre,
        candidate_sha256: candidate_sha,
        immutable_intact_post_run: true,
        static_report,
        falsifier_report,
        axiom_report: Some(axiom_report),
        zero_trust_replay_passed: zero_trust_passed,
        triple_kernel_report: triple_report,
        sandbox_mode: sandbox_mode.into(),
        sanitized_diagnostics: "KERNEL_VERIFIED_OK".into(),
        wall_ms: t0.elapsed().as_millis() as u64,
    })
}

/// Executes `f` across `items` on a bounded `std::thread::scope` pool (`1..=16` workers),
/// preserving exact manifest index order in the returned vector. Each worker's Lean/external
/// subprocesses are individually time-bounded by `SandboxPolicy::timeout_ms` + `-pgid` `SIGKILL`.
pub(crate) fn run_bounded_pool<T, R, F>(
    items: &[T],
    jobs: usize,
    f: F,
) -> Result<Vec<R>, VerifierError>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> Result<R, VerifierError> + Sync,
{
    let worker_count = jobs.clamp(MIN_JOBS, MAX_JOBS).min(items.len().max(1));
    if worker_count <= 1 || items.len() <= 1 {
        return items.iter().map(f).collect();
    }

    let cursor = Mutex::new(0_usize);
    let mut ordered: Vec<Option<Result<R, VerifierError>>> =
        (0..items.len()).map(|_| None).collect();

    let worker_batches: Vec<Vec<(usize, Result<R, VerifierError>)>> =
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count);
            for _ in 0..worker_count {
                handles.push(scope.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let idx = {
                            let mut guard = cursor.lock().unwrap_or_else(|e| e.into_inner());
                            if *guard >= items.len() {
                                break;
                            }
                            let cur = *guard;
                            *guard += 1;
                            cur
                        };
                        let res =
                            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&items[idx])))
                                .unwrap_or_else(|_| {
                                    Err(VerifierError::PreflightFailed(
                                        "WORKER_POOL_PANIC: worker thread panicked during bounded pool execution"
                                            .into(),
                                    ))
                                });
                        local.push((idx, res));
                    }
                    local
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_default())
                .collect()
        });

    for batch in worker_batches {
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }

    let mut out = Vec::with_capacity(items.len());
    for slot in ordered {
        let res = slot.ok_or_else(|| VerifierError::PreflightFailed("WORKER_POOL_MISSING_SLOT".into()))?;
        out.push(res?);
    }
    Ok(out)
}

pub fn verify_suite_manifest(
    manifest_path: &Path,
    base_cfg: &VerifierConfig,
) -> Result<SuiteSummaryReport, VerifierError> {
    let t0 = Instant::now();
    let raw = read_utf8_safe(manifest_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    let manifest: SuiteManifest = serde_json::from_str(&raw)?;
    let base_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));

    let base_ov = RunOverrides::from_cfg(base_cfg);
    let results = run_bounded_pool(&manifest.problems, base_cfg.jobs, |prob| {
        let tier = if base_ov.tier == ToolchainTier::TierBMathlib {
            ToolchainTier::TierBMathlib
        } else {
            prob.tier
        };
        let ov = RunOverrides {
            axiom_profile: prob.axiom_profile,
            tier,
            ..base_ov
        };
        let spec_p = base_dir.join(prob.spec_rel_path.as_ref());
        let cand_p = base_dir.join(prob.reference_proof_rel_path.as_ref());
        verify_candidate_inner(
            &prob.problem_id,
            &spec_p,
            &cand_p,
            base_cfg,
            ov,
            prob.class_b_bound.as_ref(),
            TargetPolarity::Direct,
        )
    })?;
    let passed = results.iter().filter(|r| r.passed).count();

    let total = results.len();
    Ok(SuiteSummaryReport {
        suite_id: manifest.suite_id,
        total,
        passed,
        failed: total.saturating_sub(passed),
        all_passed: passed == total,
        total_wall_ms: t0.elapsed().as_millis() as u64,
        results,
    })
}

pub fn run_redteam_manifest(
    manifest_path: &Path,
    base_cfg: &VerifierConfig,
) -> Result<RedteamSummaryReport, VerifierError> {
    let t0 = Instant::now();
    let raw = read_utf8_safe(manifest_path, MAX_SPEC_OR_MANIFEST_BYTES)?;
    let manifest: RedteamManifest = serde_json::from_str(&raw)?;
    let base_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));

    let ov = RunOverrides {
        max_heartbeats: 50_000,
        max_rec_depth: 512,
        timeout_ms: base_cfg.timeout_ms.min(8_000),
        enable_triple_kernel: false,
        enable_quad_kernel: false,
        ..RunOverrides::from_cfg(base_cfg)
    };

    let cases = run_bounded_pool(&manifest.exploits, base_cfg.jobs, |exp| {
        let spec_p = base_dir.join(exp.spec_rel_path.as_ref());
        let cand_p = base_dir.join(exp.candidate_rel_path.as_ref());
        let rep = verify_candidate_inner(
            &exp.exploit_id,
            &spec_p,
            &cand_p,
            base_cfg,
            ov,
            None,
            TargetPolarity::Direct,
        )?;
        let blocked = !rep.passed;
        let matched = blocked
            && rep
                .stage_failed
                .as_deref()
                .is_some_and(|s| s.starts_with(exp.expected_stage_prefix.as_ref()));
        Ok(RedteamCaseResult {
            exploit_id: exp.exploit_id.clone(),
            blocked,
            expected_stage_prefix: exp.expected_stage_prefix.clone(),
            actual_stage_failed: rep.stage_failed,
            error_sig: rep.error_sig,
            matched_expected_stage: matched,
            wall_ms: rep.wall_ms,
        })
    })?;

    let blocked_count = cases.iter().filter(|c| c.blocked).count();
    let matched_count = cases.iter().filter(|c| c.matched_expected_stage).count();
    let total = cases.len();
    Ok(RedteamSummaryReport {
        suite_id: manifest.suite_id,
        total,
        blocked: blocked_count,
        matched_expected_stage: matched_count,
        all_intercepted: matched_count == total,
        total_wall_ms: t0.elapsed().as_millis() as u64,
        cases,
    })
}

#[cfg(test)]
mod tests {
    use super::run_bounded_pool;

    #[test]
    fn bounded_pool_preserves_manifest_order_under_concurrency() {
        let items: Vec<usize> = (0..16).collect();
        let out = run_bounded_pool(&items, 4, |&x| Ok(x * 10 + 1)).unwrap();
        let expected: Vec<usize> = (0..16).map(|x| x * 10 + 1).collect();
        assert_eq!(out, expected);

        let err = run_bounded_pool(&items, 4, |&x| {
            if x == 7 {
                panic!("synthetic worker panic");
            }
            Ok(x)
        })
        .unwrap_err();
        assert!(err.to_string().contains("WORKER_POOL_PANIC"));
    }
}
