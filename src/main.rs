#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use triple_kernel_lean4_tcb::error::VerifierError;
use triple_kernel_lean4_tcb::harness::AxiomProfile;
use triple_kernel_lean4_tcb::runner::{
    run_redteam_manifest, verify_candidate, verify_suite_manifest, VerifierConfig,
};
use triple_kernel_lean4_tcb::silicon_gate::verify_silicon_manifest;

const VERSION: &str = env!("CARGO_PKG_VERSION");

const USAGE: &str = "\
triple-kernel-lean4-tcb v0.1.0 — Zero-Trust Multi-Kernel Lean 4 TCB & Silicon Gate (NoHuman Lab)

USAGE:
  triple-kernel-lean4-tcb --version | -V
  triple-kernel-lean4-tcb --help | -h
  triple-kernel-lean4-tcb verify-proof --spec <Spec.lean> --candidate <CandidateProof.lean>
      [--problem-id <id>] [--lean-bin <path>] [--axiom-profile constructive|classical]
      [--timeout-ms <250..120000>] [--max-heartbeats <N>] [--forbid-marker <str>]
      [--triple-kernel] [--json]
  triple-kernel-lean4-tcb verify-suite --manifest <manifest.json>
      [--lean-bin <path>] [--triple-kernel] [--json]
  triple-kernel-lean4-tcb run-redteam --manifest <redteam_manifest.json>
      [--lean-bin <path>] [--json]
  triple-kernel-lean4-tcb verify-silicon-gate --manifest <false_green_manifest.json> [--json]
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
        "verify-proof" => cmd_verify_proof(&args[1..]),
        "verify-suite" => cmd_verify_suite(&args[1..]),
        "run-redteam" => cmd_run_redteam(&args[1..]),
        "verify-silicon-gate" => cmd_verify_silicon(&args[1..]),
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
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--spec" => spec = Some(PathBuf::from(take_value(args, &mut i, "--spec")?)),
            "--candidate" => {
                candidate = Some(PathBuf::from(take_value(args, &mut i, "--candidate")?));
            }
            "--problem-id" => problem_id = take_value(args, &mut i, "--problem-id")?.to_owned(),
            "--lean-bin" => cfg.lean_bin = Some(PathBuf::from(take_value(args, &mut i, "--lean-bin")?)),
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
            "--triple-kernel" => cfg.enable_triple_kernel = true,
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
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(0);
            }
            "--manifest" => manifest = Some(PathBuf::from(take_value(args, &mut i, "--manifest")?)),
            "--lean-bin" => cfg.lean_bin = Some(PathBuf::from(take_value(args, &mut i, "--lean-bin")?)),
            "--triple-kernel" => cfg.enable_triple_kernel = true,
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
