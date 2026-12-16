//! Stage 5b — Triple-Kernel Zero-Trust Audit (`lean --trust=0` + `con-ron` + `nanoda_bin`).

use std::fs::{self, File, OpenOptions};
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::error::VerifierError;
use crate::harness::{AxiomProfile, EXPECTED_TARGET_TYPE_CONST};
use crate::sandbox::{
    base_lean_flags, run_sandboxed_bin, sanitize_diagnostics, CmdResult, SandboxPolicy,
    ScratchDirGuard,
};
use crate::sha256::{sha256_file_safe, MAX_TOOLCHAIN_BIN_BYTES};
#[cfg(unix)]
use crate::sha256::UNIX_SAFE_OPEN_FLAGS;

mod ndjson;
pub use ndjson::{
    audit_ndjson_export_stream, audit_ndjson_export_stream_bounded,
    audit_ndjson_export_stream_typed, extract_lean_compile_excerpt,
    parse_conleche_accepted_declarations, parse_conron_accepted_declarations,
    parse_nanoda_checked_declarations, DEFAULT_MAX_NAME_HEAP_BYTES, MAX_COMPILE_DIAG_BYTES,
    MAX_COMPILE_EXCERPT_BYTES, MAX_NAME_CHAIN_DEPTH, MAX_NAME_HEAP_BYTES, MAX_NDJSON_LINE_BYTES,
    MAX_NDJSON_RECORD_LINES, MAX_TRACKED_CONST_EXPRS, MAX_TRACKED_NAMES, MIN_ACCEPTED_DECLS,
    MIN_CONLECHE_ACCEPTED_DECLS, MIN_CONRON_ACCEPTED_DECLS, MIN_EXPORT_BYTES,
    MIN_NAME_HEAP_BYTES, MIN_NANODA_CHECKED_DECLS, MIN_NDJSON_LINE_BYTES,
    MIN_NDJSON_RECORD_LINES, NdjsonAuditOutcome,
};

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelPolicy {
    #[default]
    All,
    Quorum,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelVerdict {
    Accepted,
    Declined,
    Rejected,
    Error,
    Skipped,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConronReport {
    pub passed: bool,
    pub declarations_accepted: u64,
    pub target_decl_present: bool,
    pub axioms_found: Box<[Box<str>]>,
    pub export_bytes: u64,
    pub export_ndjson_sha256: Box<str>,
    pub conron_bin_sha256: Box<str>,
    pub wall_ms: u64,
    pub reason: Option<Box<str>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConlecheReport {
    pub status: KernelVerdict,
    pub passed: bool,
    pub declarations_accepted: u64,
    pub conleche_bin_sha256: Box<str>,
    pub wall_ms: u64,
    pub reason: Option<Box<str>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TripleKernelReport {
    pub passed: bool,
    pub kernel_policy: KernelPolicy,
    pub conron: ConronReport,
    pub conron_status: KernelVerdict,
    pub nanoda_passed: bool,
    pub nanoda_status: KernelVerdict,
    pub nanoda_declarations: u64,
    pub nanoda_bin_sha256: Box<str>,
    pub conleche: Option<ConlecheReport>,
    pub wall_ms: u64,
    pub reason: Option<Box<str>>,
}

/// Classifies an external kernel subprocess outcome into a structured `KernelVerdict`.
#[must_use]
pub fn classify_kernel_verdict(res: &CmdResult, decls: Option<u64>) -> KernelVerdict {
    if res.timed_out {
        return KernelVerdict::Error;
    }
    match res.exit_code {
        Some(0) => {
            if decls.is_some() {
                KernelVerdict::Accepted
            } else {
                KernelVerdict::Error
            }
        }
        Some(1) => KernelVerdict::Rejected,
        Some(2) => KernelVerdict::Declined,
        _ => KernelVerdict::Error,
    }
}

/// Evaluates `KernelPolicy::All` or `KernelPolicy::Quorum` across enabled external kernels.
#[must_use]
pub fn evaluate_kernel_policy(
    policy: KernelPolicy,
    lean_zero_trust_passed: bool,
    enabled_verdicts: &[KernelVerdict],
) -> bool {
    if !lean_zero_trust_passed || enabled_verdicts.is_empty() {
        return false;
    }
    match policy {
        KernelPolicy::All => enabled_verdicts
            .iter()
            .all(|&v| v == KernelVerdict::Accepted),
        KernelPolicy::Quorum => {
            let any_hard_fail = enabled_verdicts
                .iter()
                .any(|&v| matches!(v, KernelVerdict::Rejected | KernelVerdict::Error));
            let any_accepted = enabled_verdicts.contains(&KernelVerdict::Accepted);
            !any_hard_fail && any_accepted
        }
    }
}

fn format_kernel_outcome_reason(
    label: &str,
    verdict: KernelVerdict,
    res: &CmdResult,
    out: &str,
    scratch_dir: &Path,
    extra_markers: &[Box<str>],
) -> Option<Box<str>> {
    let tag = match verdict {
        KernelVerdict::Accepted | KernelVerdict::Skipped => return None,
        KernelVerdict::Declined => "DECLINED",
        KernelVerdict::Rejected => "REJECTED",
        KernelVerdict::Error => "ERROR",
    };
    let diag = sanitize_diagnostics(out, scratch_dir, extra_markers);
    Some(
        format!(
            "{label}_{tag}(code={:?}, timeout={}): {diag}",
            res.exit_code, res.timed_out
        )
        .into_boxed_str(),
    )
}

fn fail_triple(
    kernel_policy: KernelPolicy,
    conron_sha: Box<str>,
    nanoda_sha: Box<str>,
    t0: Instant,
    reason: &str,
) -> TripleKernelReport {
    let wall_ms = t0.elapsed().as_millis() as u64;
    let conron = ConronReport {
        passed: false,
        declarations_accepted: 0,
        target_decl_present: false,
        axioms_found: Box::new([]),
        export_bytes: 0,
        export_ndjson_sha256: "".into(),
        conron_bin_sha256: conron_sha,
        wall_ms,
        reason: Some(reason.into()),
    };
    TripleKernelReport {
        passed: false,
        kernel_policy,
        conron,
        conron_status: KernelVerdict::Error,
        nanoda_passed: false,
        nanoda_status: KernelVerdict::Skipped,
        nanoda_declarations: 0,
        nanoda_bin_sha256: nanoda_sha,
        conleche: None,
        wall_ms,
        reason: Some(reason.into()),
    }
}

fn create_private_file(path: &Path) -> Result<File, VerifierError> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600).custom_flags(UNIX_SAFE_OPEN_FLAGS);
    }
    opts.open(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })
}

struct ToolchainBins<'a> {
    bin_dir: &'a Path,
    leanexport_bin: PathBuf,
    conron_bin: PathBuf,
    nanoda_bin: PathBuf,
    conleche_bin: Option<PathBuf>,
}

fn resolve_toolchain_bins(policy: &SandboxPolicy) -> Result<ToolchainBins<'_>, VerifierError> {
    let bin_dir = policy.lean_bin.parent().ok_or_else(|| {
        VerifierError::PreflightFailed("lean binary has no parent directory".into())
    })?;
    Ok(ToolchainBins {
        bin_dir,
        leanexport_bin: policy
            .leanexport_bin
            .clone()
            .unwrap_or_else(|| bin_dir.join("leanexport")),
        conron_bin: policy
            .conron_bin
            .clone()
            .unwrap_or_else(|| bin_dir.join("con-ron")),
        nanoda_bin: policy
            .nanoda_bin
            .clone()
            .unwrap_or_else(|| bin_dir.join("nanoda_bin")),
        conleche_bin: policy
            .enable_quad_kernel
            .then(|| {
                policy
                    .conleche_bin
                    .clone()
                    .unwrap_or_else(|| bin_dir.join("con-leche"))
            }),
    })
}

struct TripleKernelTarget<'a> {
    module_name: &'a str,
    export_target: &'a str,
    expected_type_const: &'a str,
    axiom_profile: AxiomProfile,
    lean_zero_trust_passed: bool,
}

/// Runs `leanexport` + strict typed NDJSON audit + `con-ron` + `nanoda_bin` (plus optional
/// `con-leche` when `policy.enable_quad_kernel` is set) directly on pre-compiled `.olean`
/// artifacts in `scratch_dir`, with pre/post SHA-256 parity across all executed binaries.
pub fn run_triple_kernel_on_scratch(
    scratch_dir: &Path,
    module_name: &str,
    export_target: &str,
    expected_type_const: &str,
    axiom_profile: AxiomProfile,
    policy: &SandboxPolicy,
    extra_forbidden_markers: &[Box<str>],
) -> Result<TripleKernelReport, VerifierError> {
    run_triple_kernel_on_scratch_with_zero_trust(
        scratch_dir,
        module_name,
        export_target,
        expected_type_const,
        axiom_profile,
        true,
        policy,
        extra_forbidden_markers,
    )
}

/// Variant of `run_triple_kernel_on_scratch` receiving the explicit Stage 5 `lean --trust=0` pass flag.
#[allow(clippy::too_many_arguments)]
pub fn run_triple_kernel_on_scratch_with_zero_trust(
    scratch_dir: &Path,
    module_name: &str,
    export_target: &str,
    expected_type_const: &str,
    axiom_profile: AxiomProfile,
    lean_zero_trust_passed: bool,
    policy: &SandboxPolicy,
    extra_forbidden_markers: &[Box<str>],
) -> Result<TripleKernelReport, VerifierError> {
    let bins = resolve_toolchain_bins(policy)?;
    let target = TripleKernelTarget {
        module_name,
        export_target,
        expected_type_const,
        axiom_profile,
        lean_zero_trust_passed,
    };
    run_triple_kernel_with_bins(&bins, scratch_dir, &target, policy, extra_forbidden_markers)
}

fn run_triple_kernel_with_bins(
    bins: &ToolchainBins<'_>,
    scratch_dir: &Path,
    target: &TripleKernelTarget<'_>,
    policy: &SandboxPolicy,
    extra_forbidden_markers: &[Box<str>],
) -> Result<TripleKernelReport, VerifierError> {
    let t0 = Instant::now();

    let lean_sha_pre = sha256_file_safe(&policy.lean_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let export_bin_sha_pre = sha256_file_safe(&bins.leanexport_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let conron_sha_pre = sha256_file_safe(&bins.conron_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let nanoda_sha_pre = sha256_file_safe(&bins.nanoda_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let conleche_sha_pre = bins
        .conleche_bin
        .as_deref()
        .map(|p| sha256_file_safe(p, MAX_TOOLCHAIN_BIN_BYTES))
        .transpose()?;

    let export_p = scratch_dir.join("export.ndjson");
    let out_file = create_private_file(&export_p)?;
    let exp_args = [target.module_name, "--", target.export_target];
    let exp_res = run_sandboxed_bin(
        &bins.leanexport_bin,
        &exp_args,
        bins.bin_dir,
        scratch_dir,
        policy,
        Some(out_file),
    )?;
    if exp_res.exit_code != Some(0) || exp_res.timed_out {
        let diag = sanitize_diagnostics(
            &exp_res.stderr,
            scratch_dir,
            extra_forbidden_markers,
        );
        let msg = format!("LEANEXPORT_FAILED: {diag}");
        return Ok(fail_triple(
            policy.kernel_policy,
            conron_sha_pre,
            nanoda_sha_pre,
            t0,
            &msg,
        ));
    }

    let export_bytes = fs::metadata(&export_p).map_or(0, |m| m.len());
    if export_bytes < MIN_EXPORT_BYTES {
        return Ok(fail_triple(
            policy.kernel_policy,
            conron_sha_pre,
            nanoda_sha_pre,
            t0,
            "EXPORT_TOO_SMALL: empty or truncated NDJSON",
        ));
    }
    let export_sha = sha256_file_safe(&export_p, policy.rlimit_fsize_bytes)?;
    let (target_present, axioms_found) = match audit_ndjson_export_stream_typed(
        &export_p,
        target.export_target,
        Some(target.expected_type_const),
        target.axiom_profile,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    ) {
        Ok(res) => res,
        Err(e) => {
            let msg = format!("{e}");
            return Ok(fail_triple(
                policy.kernel_policy,
                conron_sha_pre,
                nanoda_sha_pre,
                t0,
                &msg,
            ));
        }
    };
    if !target_present {
        return Ok(fail_triple(
            policy.kernel_policy,
            conron_sha_pre,
            nanoda_sha_pre,
            t0,
            "TARGET_THM_MISSING: target declaration absent from NDJSON export",
        ));
    }

    let cr_args = ["--verified", "--jobs=1", "export.ndjson"];
    let cr_res = run_sandboxed_bin(
        &bins.conron_bin,
        &cr_args,
        bins.bin_dir,
        scratch_dir,
        policy,
        None,
    )?;
    let cr_out = format!("{}\n{}", cr_res.stdout, cr_res.stderr);
    let cr_decls = parse_conron_accepted_declarations(&cr_out, MIN_CONRON_ACCEPTED_DECLS);
    let cr_status = classify_kernel_verdict(&cr_res, cr_decls);
    let cr_passed = cr_status == KernelVerdict::Accepted;
    let cr_reason = format_kernel_outcome_reason(
        "CONRON",
        cr_status,
        &cr_res,
        &cr_out,
        scratch_dir,
        extra_forbidden_markers,
    );

    let nanoda_cfg_p = scratch_dir.join("nanoda_cfg.json");
    let cfg_json = serde_json::json!({
        "export_file_path": "export.ndjson",
        "use_stdin": false,
        "permitted_axioms": target.axiom_profile.allowed_axioms(),
        "unpermitted_axiom_hard_error": true,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true
    });
    let mut cfg_file = create_private_file(&nanoda_cfg_p)?;
    let cfg_bytes = serde_json::to_vec(&cfg_json)?;
    cfg_file
        .write_all(&cfg_bytes)
        .map_err(|source| VerifierError::Io {
            path: nanoda_cfg_p,
            source,
        })?;
    drop(cfg_file);

    let n_args = ["nanoda_cfg.json"];
    let n_res = run_sandboxed_bin(
        &bins.nanoda_bin,
        &n_args,
        bins.bin_dir,
        scratch_dir,
        policy,
        None,
    )?;
    let n_out = format!("{}\n{}", n_res.stdout, n_res.stderr);
    let n_decls = parse_nanoda_checked_declarations(&n_out, MIN_NANODA_CHECKED_DECLS);
    let n_status = classify_kernel_verdict(&n_res, n_decls);
    let n_passed = n_status == KernelVerdict::Accepted;
    let n_reason = format_kernel_outcome_reason(
        "NANODA",
        n_status,
        &n_res,
        &n_out,
        scratch_dir,
        extra_forbidden_markers,
    );

    let mut conleche_report: Option<ConlecheReport> = None;
    let mut conleche_sha_post_opt: Option<Box<str>> = None;
    if let Some(conleche_bin) = bins.conleche_bin.as_deref() {
        let cl_t0 = Instant::now();
        let cl_args = ["--verified", "--jobs=1", "export.ndjson"];
        let cl_res = run_sandboxed_bin(
            conleche_bin,
            &cl_args,
            bins.bin_dir,
            scratch_dir,
            policy,
            None,
        )?;
        let cl_out = format!("{}\n{}", cl_res.stdout, cl_res.stderr);
        let cl_decls = parse_conleche_accepted_declarations(&cl_out, MIN_CONLECHE_ACCEPTED_DECLS);
        let cl_status = classify_kernel_verdict(&cl_res, cl_decls);
        let cl_passed = cl_status == KernelVerdict::Accepted;
        let cl_reason = format_kernel_outcome_reason(
            "CONLECHE",
            cl_status,
            &cl_res,
            &cl_out,
            scratch_dir,
            extra_forbidden_markers,
        );
        let cl_sha_post = sha256_file_safe(conleche_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
        conleche_sha_post_opt = Some(cl_sha_post.clone());
        conleche_report = Some(ConlecheReport {
            status: cl_status,
            passed: cl_passed,
            declarations_accepted: cl_decls.unwrap_or(0),
            conleche_bin_sha256: cl_sha_post,
            wall_ms: cl_t0.elapsed().as_millis() as u64,
            reason: cl_reason,
        });
    }

    let lean_sha_post = sha256_file_safe(&policy.lean_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let export_bin_sha_post = sha256_file_safe(&bins.leanexport_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let conron_sha_post = sha256_file_safe(&bins.conron_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let nanoda_sha_post = sha256_file_safe(&bins.nanoda_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    if lean_sha_pre != lean_sha_post
        || export_bin_sha_pre != export_bin_sha_post
        || conron_sha_pre != conron_sha_post
        || nanoda_sha_pre != nanoda_sha_post
        || conleche_sha_pre != conleche_sha_post_opt
    {
        return Err(VerifierError::ImmutableViolation(
            "TOOLCHAIN_BINARY_DRIFT: checker binary mutated during triple-kernel audit".into(),
        ));
    }

    let wall_ms = t0.elapsed().as_millis() as u64;
    let mut verdicts = Vec::with_capacity(3);
    verdicts.push(cr_status);
    verdicts.push(n_status);
    if let Some(ref cl) = conleche_report {
        verdicts.push(cl.status);
    }
    let passed = evaluate_kernel_policy(
        policy.kernel_policy,
        target.lean_zero_trust_passed,
        &verdicts,
    );

    let combined_reason = if passed {
        None
    } else if !target.lean_zero_trust_passed {
        Some("LEAN_ZERO_TRUST_REQUIRED: lean --trust=0 prerequisite did not pass".into())
    } else {
        let mut parts: Vec<String> = Vec::new();
        if let Some(c) = cr_reason.as_deref() {
            parts.push(format!("con-ron: {c}"));
        }
        if let Some(n) = n_reason.as_deref() {
            parts.push(format!("nanoda: {n}"));
        }
        if let Some(cl_r) = conleche_report.as_ref().and_then(|c| c.reason.as_deref()) {
            parts.push(format!("con-leche: {cl_r}"));
        }
        if parts.is_empty() {
            Some("KERNEL_POLICY_UNMET: multi-kernel policy rejected verdict".into())
        } else {
            Some(parts.join(" | ").into_boxed_str())
        }
    };

    Ok(TripleKernelReport {
        passed,
        kernel_policy: policy.kernel_policy,
        conron: ConronReport {
            passed: cr_passed,
            declarations_accepted: cr_decls.unwrap_or(0),
            target_decl_present: target_present,
            axioms_found,
            export_bytes,
            export_ndjson_sha256: export_sha,
            conron_bin_sha256: conron_sha_post,
            wall_ms,
            reason: cr_reason,
        },
        conron_status: cr_status,
        nanoda_passed: n_passed,
        nanoda_status: n_status,
        nanoda_declarations: n_decls.unwrap_or(0),
        nanoda_bin_sha256: nanoda_sha_post,
        conleche: conleche_report,
        wall_ms,
        reason: combined_reason,
    })
}

fn build_lean_compile_args<'a>(
    base_flags: &'a [String],
    olean_name: &'a str,
    src_name: &'a str,
) -> Vec<&'a str> {
    let mut args = Vec::with_capacity(base_flags.len() + 3);
    args.extend(base_flags.iter().map(String::as_str));
    args.extend(["-o", olean_name, src_name]);
    args
}

/// Compiles `spec_src`, `candidate_src`, and a standalone `ParanoidHarness` in an ephemeral
/// scratch directory, then delegates to `run_triple_kernel_with_bins`.
pub fn run_triple_kernel_audit(
    spec_src: &str,
    candidate_src: &str,
    axiom_profile: AxiomProfile,
    policy: &SandboxPolicy,
    extra_forbidden_markers: &[Box<str>],
) -> Result<TripleKernelReport, VerifierError> {
    let t0 = Instant::now();
    let bins = resolve_toolchain_bins(policy)?;
    let conron_sha_pre = sha256_file_safe(&bins.conron_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let nanoda_sha_pre = sha256_file_safe(&bins.nanoda_bin, MAX_TOOLCHAIN_BIN_BYTES)?;

    let scratch = ScratchDirGuard::create_secure()?;
    let harness_src = format!(
        "import Spec\nimport CandidateProof\nnamespace ParanoidHarness\n\
         theorem goal_checked : {EXPECTED_TARGET_TYPE_CONST} := @CandidateProof.solution\n\
         end ParanoidHarness\n"
    );
    let export_target = "ParanoidHarness.goal_checked";

    for (name, body) in [
        ("Spec.lean", spec_src.as_bytes()),
        ("CandidateProof.lean", candidate_src.as_bytes()),
        ("ParanoidHarness.lean", harness_src.as_bytes()),
    ] {
        let p = scratch.path.join(name);
        fs::write(&p, body).map_err(|source| VerifierError::Io { path: p, source })?;
    }

    let mut audit_policy = policy.clone();
    audit_policy.max_heartbeats = policy.max_heartbeats.max(3_000_000);
    audit_policy.max_rec_depth = policy.max_rec_depth.max(4_096);
    audit_policy.lean_mem_mb = policy.lean_mem_mb.max(1_024);

    let base_flags = base_lean_flags(&audit_policy, &scratch.path, true);
    for (src_name, olean_name) in [
        ("Spec.lean", "Spec.olean"),
        ("CandidateProof.lean", "CandidateProof.olean"),
        ("ParanoidHarness.lean", "ParanoidHarness.olean"),
    ] {
        let c_args = build_lean_compile_args(&base_flags, olean_name, src_name);
        let res = run_sandboxed_bin(
            &audit_policy.lean_bin,
            &c_args,
            bins.bin_dir,
            &scratch.path,
            &audit_policy,
            None,
        )?;
        if res.exit_code != Some(0) || res.timed_out {
            let highlight = extract_lean_compile_excerpt(
                &format!("{}\n{}", res.stdout, res.stderr),
                src_name,
                res.timed_out,
                &scratch.path,
                extra_forbidden_markers,
            );
            let msg = format!("TRIPLE_COMPILE_FAIL({src_name}): {highlight}");
            return Ok(fail_triple(
                audit_policy.kernel_policy,
                conron_sha_pre,
                nanoda_sha_pre,
                t0,
                &msg,
            ));
        }
    }

    let target = TripleKernelTarget {
        module_name: "ParanoidHarness",
        export_target,
        expected_type_const: EXPECTED_TARGET_TYPE_CONST,
        axiom_profile,
        lean_zero_trust_passed: true,
    };
    run_triple_kernel_with_bins(&bins, &scratch.path, &target, &audit_policy, extra_forbidden_markers)
}
