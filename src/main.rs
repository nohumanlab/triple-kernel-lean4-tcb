#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use triple_kernel_lean4_tcb::brick_capsule::{compile_brick, CompileBrickRequest};
use triple_kernel_lean4_tcb::error::VerifierError;
use triple_kernel_lean4_tcb::harness::AxiomProfile;
use triple_kernel_lean4_tcb::lexer::ToolchainTier;
use triple_kernel_lean4_tcb::runner::{
    run_redteam_manifest, verify_candidate, verify_suite_manifest, VerifierConfig, MAX_JOBS,
    MIN_JOBS,
};
use triple_kernel_lean4_tcb::safe_stop::verify_safe_stop_manifest;
use triple_kernel_lean4_tcb::sandbox::{run_sandbox_trampoline, SandboxIsolation};
use triple_kernel_lean4_tcb::silicon_gate::verify_silicon_manifest;
use triple_kernel_lean4_tcb::triple_kernel::KernelPolicy;
use triple_kernel_lean4_tcb::wip_triage::{triage_wip, TriageWipRequest};

const VERSION: &str = env!("CARGO_PKG_VERSION");

const USAGE: &str = "\
triple-kernel-lean4-tcb — Zero-Trust Multi-Kernel Lean 4 TCB & Silicon Gate (NoHuman Lab)

USAGE:
  triple-kernel-lean4-tcb --version | -V
  triple-kernel-lean4-tcb --help | -h
  triple-kernel-lean4-tcb verify-proof --spec <Spec.lean> --candidate <CandidateProof.lean>
      [--problem-id <id>] [--lean-bin <path>] [--leanexport-bin <path>]
      [--conron-bin <path>] [--nanoda-bin <path>] [--conleche-bin <path>]
      [--tier core|mathlib] [--lean-path <dir>] [--axiom-profile constructive|classical]
      [--timeout-ms <250..120000>] [--max-heartbeats <N>] [--forbid-marker <str>]
      [--sandbox auto|strict|rlimit-only] [--triple-kernel] [--quad-kernel]
      [--kernel-policy all|quorum] [--json]
  triple-kernel-lean4-tcb verify-suite --manifest <manifest.json>
      [--lean-bin <path>] [--leanexport-bin <path>] [--conron-bin <path>]
      [--nanoda-bin <path>] [--conleche-bin <path>] [--tier core|mathlib]
      [--lean-path <dir>] [--sandbox auto|strict|rlimit-only] [--jobs <1..=16>]
      [--triple-kernel] [--quad-kernel] [--kernel-policy all|quorum] [--json]
  triple-kernel-lean4-tcb verify-safe-stop --manifest <manifest.json>
      [--lean-bin <path>] [--sandbox auto|strict|rlimit-only] [--jobs <1..=16>] [--json]
  triple-kernel-lean4-tcb run-redteam --manifest <redteam_manifest.json>
      [--lean-bin <path>] [--sandbox auto|strict|rlimit-only] [--jobs <1..=16>] [--json]
  triple-kernel-lean4-tcb verify-silicon-gate --manifest <false_green_manifest.json> [--json]
  triple-kernel-lean4-tcb compile-brick --spec <Spec.lean> --candidate <Proof.lean>
      --kernel <file> [--silicon-receipt <json>] --out <brick.v1.json>
      [--problem-id <id>] [--lean-bin <path>] [--leanexport-bin <path>]
      [--conron-bin <path>] [--nanoda-bin <path>] [--conleche-bin <path>]
      [--tier core|mathlib] [--lean-path <dir>] [--axiom-profile constructive|classical]
      [--forbid-marker <str>] [--sandbox auto|strict|rlimit-only] [--triple-kernel]
      [--quad-kernel] [--kernel-policy all|quorum] [--structural-only] [--json]
  triple-kernel-lean4-tcb triage-wip --porcelain <file> [--repo-label <slug>]
      --out <triage_plan.v1.json> [--core-prefix <prefix>] [--forbid-marker <str>] [--json]
";

fn take_value<'a>(
    args: &'a [String],
    idx: &mut usize,
    flag: &str,
) -> Result<&'a str, VerifierError> {
    let next = *idx + 1;
    let Some(val) = args.get(next) else {
        return Err(VerifierError::InvalidConfig(
            format!("missing value after '{flag}'").into(),
        ));
    };
    if val.starts_with("--") {
        return Err(VerifierError::InvalidConfig(
            format!("expected value after '{flag}', got flag '{val}'").into(),
        ));
    }
    *idx = next;
    Ok(val.as_str())
}

fn parse_axiom_profile(raw: &str) -> Result<AxiomProfile, VerifierError> {
    match raw {
        "constructive" => Ok(AxiomProfile::Constructive),
        "classical" => Ok(AxiomProfile::Classical),
        other => Err(VerifierError::InvalidConfig(
            format!("invalid --axiom-profile '{other}' (expected constructive|classical)").into(),
        )),
    }
}

fn parse_sandbox_isolation(raw: &str) -> Result<SandboxIsolation, VerifierError> {
    match raw {
        "auto" => Ok(SandboxIsolation::Auto),
        "strict" => Ok(SandboxIsolation::Strict),
        "rlimit-only" | "rlimit_only" => Ok(SandboxIsolation::RlimitOnly),
        other => Err(VerifierError::InvalidConfig(
            format!("invalid --sandbox '{other}' (expected auto|strict|rlimit-only)").into(),
        )),
    }
}

fn parse_toolchain_tier(raw: &str) -> Result<ToolchainTier, VerifierError> {
    match raw {
        "core" | "tier_a_core" => Ok(ToolchainTier::TierACore),
        "mathlib" | "tier_b_mathlib" => Ok(ToolchainTier::TierBMathlib),
        other => Err(VerifierError::InvalidConfig(
            format!("invalid --tier '{other}' (expected core|mathlib)").into(),
        )),
    }
}

fn parse_kernel_policy(raw: &str) -> Result<KernelPolicy, VerifierError> {
    match raw {
        "all" => Ok(KernelPolicy::All),
        "quorum" => Ok(KernelPolicy::Quorum),
        other => Err(VerifierError::InvalidConfig(
            format!("invalid --kernel-policy '{other}' (expected all|quorum)").into(),
        )),
    }
}

fn parse_jobs(raw: &str) -> Result<usize, VerifierError> {
    let n = raw.parse::<usize>().map_err(|_| {
        VerifierError::InvalidConfig(format!("invalid --jobs '{raw}' (expected 1..=16)").into())
    })?;
    if !(MIN_JOBS..=MAX_JOBS).contains(&n) {
        return Err(VerifierError::InvalidConfig(
            format!("invalid --jobs '{n}' (expected {MIN_JOBS}..={MAX_JOBS})").into(),
        ));
    }
    Ok(n)
}

fn try_parse_multi_kernel_flag(
    flag: &str,
    args: &[String],
    idx: &mut usize,
    cfg: &mut VerifierConfig,
) -> Result<bool, VerifierError> {
    match flag {
        "--lean-bin" => cfg.lean_bin = Some(PathBuf::from(take_value(args, idx, "--lean-bin")?)),
        "--leanexport-bin" => {
            cfg.leanexport_bin = Some(PathBuf::from(take_value(args, idx, "--leanexport-bin")?));
        }
        "--conron-bin" => {
            cfg.conron_bin = Some(PathBuf::from(take_value(args, idx, "--conron-bin")?));
        }
        "--nanoda-bin" => {
            cfg.nanoda_bin = Some(PathBuf::from(take_value(args, idx, "--nanoda-bin")?));
        }
        "--conleche-bin" => {
            cfg.conleche_bin = Some(PathBuf::from(take_value(args, idx, "--conleche-bin")?));
        }
        "--tier" => {
            let raw = take_value(args, idx, "--tier")?;
            cfg.tier = parse_toolchain_tier(raw)?;
        }
        "--lean-path" => {
            cfg.lean_paths
                .push(PathBuf::from(take_value(args, idx, "--lean-path")?));
        }
        "--sandbox" => {
            let raw = take_value(args, idx, "--sandbox")?;
            cfg.sandbox_isolation = parse_sandbox_isolation(raw)?;
        }
        "--triple-kernel" => cfg.enable_triple_kernel = true,
        "--quad-kernel" => {
            cfg.enable_quad_kernel = true;
            cfg.enable_triple_kernel = true;
        }
        "--kernel-policy" => {
            let raw = take_value(args, idx, "--kernel-policy")?;
            cfg.kernel_policy = parse_kernel_policy(raw)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn run_cli(args: &[String]) -> Result<u8, VerifierError> {
    let Some(cmd) = args.first().map(String::as_str) else {
        eprint!("{USAGE}");
        return Ok(1);
    };
    match cmd {
        "--help" | "-h" => {
            print!("{USAGE}");
            Ok(0)
        }
        "--version" | "-V" => {
            println!("triple-kernel-lean4-tcb {VERSION}");
            Ok(0)
        }
        "__sandbox-exec" => run_sandbox_trampoline(&args[1..]),
        "verify-proof" => cmd_verify_proof(&args[1..]),
        "verify-suite" => cmd_verify_suite(&args[1..]),
        "verify-safe-stop" => cmd_verify_safe_stop(&args[1..]),
        "run-redteam" => cmd_run_redteam(&args[1..]),
        "verify-silicon-gate" => cmd_verify_silicon(&args[1..]),
        "compile-brick" => cmd_compile_brick(&args[1..]),
        "triage-wip" => cmd_triage_wip(&args[1..]),
        other => Err(VerifierError::InvalidConfig(
            format!("unknown subcommand '{other}' (run --help)").into(),
        )),
    }
}

fn cmd_verify_proof(args: &[String]) -> Result<u8, VerifierError> {
    let mut spec: Option<PathBuf> = None;
    let mut candidate: Option<PathBuf> = None;
    let mut problem_id = "ad_hoc_proof".to_owned();
    let mut cfg = VerifierConfig::default();
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if try_parse_multi_kernel_flag(flag, args, &mut i, &mut cfg)? {
            i += 1;
            continue;
        }
        match flag {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--spec" => spec = Some(PathBuf::from(take_value(args, &mut i, "--spec")?)),
            "--candidate" => {
                candidate = Some(PathBuf::from(take_value(args, &mut i, "--candidate")?));
            }
            "--problem-id" => problem_id = take_value(args, &mut i, "--problem-id")?.to_owned(),
            "--axiom-profile" => {
                let raw = take_value(args, &mut i, "--axiom-profile")?;
                cfg.axiom_profile = parse_axiom_profile(raw)?;
            }
            "--timeout-ms" => {
                let raw = take_value(args, &mut i, "--timeout-ms")?;
                cfg.timeout_ms = raw.parse::<u64>().map_err(|_| {
                    VerifierError::InvalidConfig(format!("invalid --timeout-ms '{raw}'").into())
                })?;
            }
            "--max-heartbeats" => {
                let raw = take_value(args, &mut i, "--max-heartbeats")?;
                cfg.max_heartbeats = raw.parse::<u64>().map_err(|_| {
                    VerifierError::InvalidConfig(format!("invalid --max-heartbeats '{raw}'").into())
                })?;
            }
            "--forbid-marker" => {
                let m = take_value(args, &mut i, "--forbid-marker")?;
                cfg.extra_forbidden_markers.push(m.into());
            }
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in verify-proof").into(),
                ));
            }
        }
        i += 1;
    }

    let spec_p = spec.ok_or_else(|| VerifierError::InvalidConfig("missing --spec".into()))?;
    let cand_p =
        candidate.ok_or_else(|| VerifierError::InvalidConfig("missing --candidate".into()))?;
    let report = verify_candidate(&problem_id, &spec_p, &cand_p, &cfg, None)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "verify-proof {}: passed={} wall_ms={} diag={}",
            report.problem_id, report.passed, report.wall_ms, report.sanitized_diagnostics
        );
    }
    Ok(if report.passed { 0 } else { 2 })
}

fn cmd_verify_suite(args: &[String]) -> Result<u8, VerifierError> {
    let mut manifest: Option<PathBuf> = None;
    let mut cfg = VerifierConfig::default();
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if try_parse_multi_kernel_flag(flag, args, &mut i, &mut cfg)? {
            i += 1;
            continue;
        }
        match flag {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--manifest" => manifest = Some(PathBuf::from(take_value(args, &mut i, "--manifest")?)),
            "--jobs" => {
                let raw = take_value(args, &mut i, "--jobs")?;
                cfg.jobs = parse_jobs(raw)?;
            }
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in verify-suite").into(),
                ));
            }
        }
        i += 1;
    }

    let m_path =
        manifest.ok_or_else(|| VerifierError::InvalidConfig("missing --manifest".into()))?;
    let report = verify_suite_manifest(&m_path, &cfg)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "verify-suite {}: {}/{} passed (wall_ms={})",
            report.suite_id, report.passed, report.total, report.total_wall_ms
        );
    }
    Ok(if report.all_passed { 0 } else { 2 })
}

fn cmd_verify_safe_stop(args: &[String]) -> Result<u8, VerifierError> {
    let mut manifest: Option<PathBuf> = None;
    let mut cfg = VerifierConfig::default();
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--manifest" => manifest = Some(PathBuf::from(take_value(args, &mut i, "--manifest")?)),
            "--lean-bin" => cfg.lean_bin = Some(PathBuf::from(take_value(args, &mut i, "--lean-bin")?)),
            "--sandbox" => {
                let raw = take_value(args, &mut i, "--sandbox")?;
                cfg.sandbox_isolation = parse_sandbox_isolation(raw)?;
            }
            "--jobs" => {
                let raw = take_value(args, &mut i, "--jobs")?;
                cfg.jobs = parse_jobs(raw)?;
            }
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in verify-safe-stop").into(),
                ));
            }
        }
        i += 1;
    }

    let m_path =
        manifest.ok_or_else(|| VerifierError::InvalidConfig("missing --manifest".into()))?;
    let report = verify_safe_stop_manifest(&m_path, &cfg)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "verify-safe-stop {}: refutations={}/{} hacks_blocked={}/{} receipts={}/{} (wall_ms={})",
            report.suite_id,
            report.refutations_verified,
            report.total,
            report.hacks_blocked,
            report.total,
            report.receipts_graded_honest,
            report.total,
            report.total_wall_ms
        );
    }
    Ok(if report.all_passed { 0 } else { 2 })
}

fn cmd_run_redteam(args: &[String]) -> Result<u8, VerifierError> {
    let mut manifest: Option<PathBuf> = None;
    let mut cfg = VerifierConfig::default();
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--manifest" => manifest = Some(PathBuf::from(take_value(args, &mut i, "--manifest")?)),
            "--lean-bin" => cfg.lean_bin = Some(PathBuf::from(take_value(args, &mut i, "--lean-bin")?)),
            "--sandbox" => {
                let raw = take_value(args, &mut i, "--sandbox")?;
                cfg.sandbox_isolation = parse_sandbox_isolation(raw)?;
            }
            "--jobs" => {
                let raw = take_value(args, &mut i, "--jobs")?;
                cfg.jobs = parse_jobs(raw)?;
            }
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in run-redteam").into(),
                ));
            }
        }
        i += 1;
    }

    let m_path =
        manifest.ok_or_else(|| VerifierError::InvalidConfig("missing --manifest".into()))?;
    let report = run_redteam_manifest(&m_path, &cfg)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "run-redteam {}: {}/{} intercepted at expected stage (wall_ms={})",
            report.suite_id, report.matched_expected_stage, report.total, report.total_wall_ms
        );
    }
    Ok(if report.all_intercepted { 0 } else { 2 })
}

fn cmd_verify_silicon(args: &[String]) -> Result<u8, VerifierError> {
    let mut manifest: Option<PathBuf> = None;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--manifest" => manifest = Some(PathBuf::from(take_value(args, &mut i, "--manifest")?)),
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in verify-silicon-gate").into(),
                ));
            }
        }
        i += 1;
    }

    let m_path =
        manifest.ok_or_else(|| VerifierError::InvalidConfig("missing --manifest".into()))?;
    let report = verify_silicon_manifest(&m_path)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "verify-silicon-gate {}: false_greens={}/{} controls={}/{} matched={}",
            report.suite_id,
            report.false_greens_caught,
            report.false_greens_expected,
            report.controls_passed,
            report.controls_expected,
            report.all_expectations_matched
        );
    }
    Ok(if report.all_expectations_matched { 0 } else { 2 })
}

fn cmd_compile_brick(args: &[String]) -> Result<u8, VerifierError> {
    let mut spec: Option<PathBuf> = None;
    let mut candidate: Option<PathBuf> = None;
    let mut kernel: Option<PathBuf> = None;
    let mut silicon_receipt: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut problem_id: Box<str> = "synapse_brick".into();
    let mut cfg = VerifierConfig::default();
    let mut structural_only = false;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if try_parse_multi_kernel_flag(flag, args, &mut i, &mut cfg)? {
            i += 1;
            continue;
        }
        match flag {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--spec" => spec = Some(PathBuf::from(take_value(args, &mut i, "--spec")?)),
            "--candidate" => {
                candidate = Some(PathBuf::from(take_value(args, &mut i, "--candidate")?));
            }
            "--kernel" => kernel = Some(PathBuf::from(take_value(args, &mut i, "--kernel")?)),
            "--silicon-receipt" => {
                silicon_receipt =
                    Some(PathBuf::from(take_value(args, &mut i, "--silicon-receipt")?));
            }
            "--out" => out = Some(PathBuf::from(take_value(args, &mut i, "--out")?)),
            "--problem-id" => problem_id = take_value(args, &mut i, "--problem-id")?.into(),
            "--axiom-profile" => {
                let raw = take_value(args, &mut i, "--axiom-profile")?;
                cfg.axiom_profile = parse_axiom_profile(raw)?;
            }
            "--forbid-marker" => {
                let m = take_value(args, &mut i, "--forbid-marker")?;
                cfg.extra_forbidden_markers.push(m.into());
            }
            "--structural-only" => structural_only = true,
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in compile-brick").into(),
                ));
            }
        }
        i += 1;
    }

    let req = CompileBrickRequest {
        problem_id,
        spec_path: spec.ok_or_else(|| VerifierError::InvalidConfig("missing --spec".into()))?,
        candidate_path: candidate
            .ok_or_else(|| VerifierError::InvalidConfig("missing --candidate".into()))?,
        kernel_path: kernel
            .ok_or_else(|| VerifierError::InvalidConfig("missing --kernel".into()))?,
        silicon_receipt_path: silicon_receipt,
        out_path: out.ok_or_else(|| VerifierError::InvalidConfig("missing --out".into()))?,
        verifier_cfg: cfg,
        structural_only,
    };
    let capsule = compile_brick(&req)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&capsule)?);
    } else {
        println!(
            "compile-brick {}: mode={:?} tier={:?} capsule_sha256={} out={}",
            capsule.problem_id,
            capsule.proof_gate_mode,
            capsule.evidence_tier,
            capsule.capsule_sha256,
            req.out_path.display()
        );
    }
    Ok(0)
}

fn cmd_triage_wip(args: &[String]) -> Result<u8, VerifierError> {
    let mut porcelain: Option<PathBuf> = None;
    let mut repo_label: Option<Box<str>> = None;
    let mut out: Option<PathBuf> = None;
    let mut extra_forbidden_markers: Vec<Box<str>> = Vec::new();
    let mut extra_core_prefixes: Vec<Box<str>> = Vec::new();
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--porcelain" => {
                porcelain = Some(PathBuf::from(take_value(args, &mut i, "--porcelain")?));
            }
            "--repo-label" => repo_label = Some(take_value(args, &mut i, "--repo-label")?.into()),
            "--out" => out = Some(PathBuf::from(take_value(args, &mut i, "--out")?)),
            "--core-prefix" => {
                let p = take_value(args, &mut i, "--core-prefix")?;
                extra_core_prefixes.push(p.into());
            }
            "--forbid-marker" => {
                let m = take_value(args, &mut i, "--forbid-marker")?;
                extra_forbidden_markers.push(m.into());
            }
            "--json" => json_out = true,
            other => {
                return Err(VerifierError::InvalidConfig(
                    format!("unknown flag '{other}' in triage-wip").into(),
                ));
            }
        }
        i += 1;
    }

    let req = TriageWipRequest {
        porcelain_path: porcelain
            .ok_or_else(|| VerifierError::InvalidConfig("missing --porcelain".into()))?,
        repo_label,
        out_path: out.ok_or_else(|| VerifierError::InvalidConfig("missing --out".into()))?,
        extra_forbidden_markers,
        extra_core_prefixes,
    };
    let plan = triage_wip(&req)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&plan)?);
    } else {
        let c = &plan.bucket_counts;
        println!(
            "triage-wip {}: total_dirty={} expand_blocked={} promote={} seal={} review={} purge={} hold={} plan_sha256={}",
            plan.repo_label,
            plan.total_dirty,
            plan.expand_blocked,
            c.promote_brick_candidate,
            c.seal_evidence_0444,
            c.review_core_patch,
            c.purge_transient_noise,
            c.unclassified_hold,
            plan.plan_sha256
        );
    }
    Ok(0)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_cli(&args) {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
        }
    }
}
