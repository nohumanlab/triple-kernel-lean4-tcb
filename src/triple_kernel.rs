//! Stage 5b — Triple-Kernel Zero-Trust Audit (`lean --trust=0` + `con-ron` + `nanoda_bin`).

use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::error::VerifierError;
use crate::harness::{AxiomProfile, EXPECTED_TARGET_TYPE_CONST};
use crate::sandbox::{
    base_lean_flags, run_sandboxed_bin, sanitize_diagnostics, SandboxPolicy, ScratchDirGuard,
};
use crate::sha256::{sha256_file_safe, MAX_TOOLCHAIN_BIN_BYTES};
#[cfg(unix)]
use crate::sha256::UNIX_SAFE_OPEN_FLAGS;

pub const MIN_EXPORT_BYTES: u64 = 1_024;
pub const MIN_ACCEPTED_DECLS: u64 = 15;
pub const MAX_NAME_CHAIN_DEPTH: u16 = 64;
pub const DEFAULT_MAX_NAME_HEAP_BYTES: usize = 64 * 1024 * 1024;
pub const MAX_NDJSON_LINE_BYTES: usize = 1024 * 1024;
pub const MAX_TRACKED_CONST_EXPRS: usize = 2_000_000;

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
pub struct TripleKernelReport {
    pub passed: bool,
    pub conron: ConronReport,
    pub nanoda_passed: bool,
    pub nanoda_declarations: u64,
    pub nanoda_bin_sha256: Box<str>,
    pub wall_ms: u64,
    pub reason: Option<Box<str>>,
}

#[must_use]
pub fn parse_conron_accepted_declarations(output: &str, min_decls: u64) -> Option<u64> {
    for line in output.lines() {
        if let Some(rest) = line.trim().strip_prefix("con-ron: accepted ") {
            if let Some(num_part) = rest.strip_suffix(" declarations (--verified)") {
                if let Ok(n) = num_part.trim().parse::<u64>() {
                    if n >= min_decls {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

#[must_use]
pub fn parse_nanoda_checked_declarations(output: &str, min_decls: u64) -> Option<u64> {
    for line in output.lines() {
        if let Some(rest) = line.trim().strip_prefix("Checked ") {
            if let Some((num_part, _)) =
                rest.split_once(" declarations with no typechecker errors")
            {
                if let Ok(n) = num_part.trim().parse::<u64>() {
                    if n >= min_decls {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// `(target_decl_present, axioms_found)` returned by streaming NDJSON audit.
pub type NdjsonAuditOutcome = (bool, Box<[Box<str>]>);

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    buf: &mut Vec<u8>,
    max_bytes: usize,
    path: &Path,
) -> Result<bool, VerifierError> {
    buf.clear();
    loop {
        let available = reader.fill_buf().map_err(|source| VerifierError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        if available.is_empty() {
            return Ok(!buf.is_empty());
        }
        if let Some(pos) = available.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len().saturating_add(take) > max_bytes {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_LINE_TOO_LARGE: line exceeds {max_bytes} bytes").into(),
                ));
            }
            buf.extend_from_slice(&available[..take]);
            reader.consume(take);
            return Ok(true);
        }
        let len = available.len();
        if buf.len().saturating_add(len) > max_bytes {
            return Err(VerifierError::InvalidConfig(
                format!("NDJSON_LINE_TOO_LARGE: line exceeds {max_bytes} bytes").into(),
            ));
        }
        buf.extend_from_slice(available);
        reader.consume(len);
    }
}

/// Audits `leanexport` NDJSON streamingly: bounds line length (`<= 1 MiB`), name depth (`<= 64`),
/// name heap bytes, and tracked const expressions (`<= 2_000_000`), rejects `"isUnsafe": true`,
/// enforces `axiom_profile`, and confirms `target_decl` is `"thm"` with `Spec.TargetStatement` type.
pub fn audit_ndjson_export_stream(
    export_path: &Path,
    target_decl: &str,
    axiom_profile: AxiomProfile,
    max_name_heap_bytes: usize,
) -> Result<NdjsonAuditOutcome, VerifierError> {
    audit_ndjson_export_stream_typed(
        export_path,
        target_decl,
        Some(EXPECTED_TARGET_TYPE_CONST),
        axiom_profile,
        max_name_heap_bytes,
    )
}

/// Audits `leanexport` NDJSON streamingly with optional strict type-constant checking on `target_decl`.
pub fn audit_ndjson_export_stream_typed(
    export_path: &Path,
    target_decl: &str,
    expected_type_const: Option<&str>,
    axiom_profile: AxiomProfile,
    max_name_heap_bytes: usize,
) -> Result<NdjsonAuditOutcome, VerifierError> {
    let f = File::open(export_path).map_err(|source| VerifierError::Io {
        path: export_path.to_path_buf(),
        source,
    })?;
    let mut reader = BufReader::new(f);
    let mut line_buf: Vec<u8> = Vec::with_capacity(4_096);
    let mut names: HashMap<u64, (Box<str>, u16)> = HashMap::with_capacity(4_096);
    names.insert(0, ("".into(), 0));
    let mut const_exprs: HashMap<u64, (u64, usize)> = HashMap::with_capacity(4_096);
    let mut total_name_bytes = 0_usize;
    let mut axioms_found: Vec<Box<str>> = Vec::new();
    let mut target_found = false;
    let mut expected_type_def_seen = false;
    let mut record_lines = 0_u64;

    while read_bounded_line(&mut reader, &mut line_buf, MAX_NDJSON_LINE_BYTES, export_path)? {
        let line = std::str::from_utf8(&line_buf).map_err(|_| {
            VerifierError::InvalidConfig("NDJSON_INVALID_UTF8: non-UTF-8 line in leanexport".into())
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        record_lines += 1;
        let val: Value = serde_json::from_str(trimmed).map_err(|_| {
            VerifierError::InvalidConfig("NDJSON_MALFORMED_LINE: invalid JSON in leanexport".into())
        })?;

        if let Some(idx) = val.get("in").and_then(Value::as_u64) {
            let (full, depth) = if let Some(s_obj) = val.get("str") {
                let pre = s_obj.get("pre").and_then(Value::as_u64).unwrap_or(0);
                let seg = s_obj.get("str").and_then(Value::as_str).unwrap_or("");
                match names.get(&pre) {
                    Some((p, d)) if !p.is_empty() => (format!("{p}.{seg}"), d.saturating_add(1)),
                    _ => (seg.to_owned(), 1),
                }
            } else if let Some(n_obj) = val.get("num") {
                let pre = n_obj.get("pre").and_then(Value::as_u64).unwrap_or(0);
                let seg = n_obj.get("i").and_then(Value::as_u64).unwrap_or(0);
                match names.get(&pre) {
                    Some((p, d)) if !p.is_empty() => (format!("{p}.{seg}"), d.saturating_add(1)),
                    _ => (seg.to_string(), 1),
                }
            } else {
                continue;
            };
            if depth > MAX_NAME_CHAIN_DEPTH {
                return Err(VerifierError::InvalidConfig(
                    "NDJSON_NAME_DEPTH_EXCEEDED: hierarchical name depth > 64".into(),
                ));
            }
            total_name_bytes = total_name_bytes.saturating_add(full.len());
            if total_name_bytes > max_name_heap_bytes {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_NAME_HEAP_CAP_EXCEEDED: > {max_name_heap_bytes} bytes").into(),
                ));
            }
            names.insert(idx, (full.into_boxed_str(), depth));
            continue;
        }

        if let Some(ie) = val.get("ie").and_then(Value::as_u64) {
            if let Some(const_obj) = val.get("const") {
                let name_id = const_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
                let us_len = const_obj
                    .get("us")
                    .and_then(Value::as_array)
                    .map_or(usize::MAX, Vec::len);
                if !const_exprs.contains_key(&ie) && const_exprs.len() >= MAX_TRACKED_CONST_EXPRS {
                    return Err(VerifierError::InvalidConfig(
                        format!(
                            "NDJSON_CONST_EXPR_CAP_EXCEEDED: > {MAX_TRACKED_CONST_EXPRS} tracked const exprs"
                        )
                        .into(),
                    ));
                }
                const_exprs.insert(ie, (name_id, us_len));
            }
            continue;
        }

        for kind in ["axiom", "def", "opaque", "thm"] {
            if let Some(k_obj) = val.get(kind) {
                let is_unsafe = k_obj.get("isUnsafe").and_then(Value::as_bool) == Some(true)
                    || (kind == "def"
                        && k_obj.get("safety").and_then(Value::as_str) == Some("unsafe"));
                if is_unsafe {
                    return Err(VerifierError::ImmutableViolation(
                        format!("NDJSON_UNSAFE_DECL: unsafe '{kind}' in kernel export").into(),
                    ));
                }
            }
        }

        if let Some(ax_obj) = val.get("axiom") {
            let name_id = ax_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
            let ax_name = names
                .get(&name_id)
                .map(|(s, _)| s.as_ref())
                .unwrap_or("<unresolved>");
            if !axiom_profile.allowed_axioms().contains(&ax_name) {
                return Err(VerifierError::InvalidConfig(
                    format!("NDJSON_FORBIDDEN_AXIOM: '{ax_name}' disallowed in {axiom_profile:?}")
                        .into(),
                ));
            }
            if !axioms_found.iter().any(|a| a.as_ref() == ax_name) {
                axioms_found.push(ax_name.into());
            }
            continue;
        }

        if let Some(def_obj) = val.get("def") {
            if let Some(expected) = expected_type_const {
                let name_id = def_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
                if names.get(&name_id).map(|(s, _)| s.as_ref()) == Some(expected) {
                    expected_type_def_seen = true;
                }
            }
            continue;
        }

        if let Some(thm_obj) = val.get("thm") {
            let name_id = thm_obj.get("name").and_then(Value::as_u64).unwrap_or(0);
            if names.get(&name_id).map(|(s, _)| s.as_ref()) == Some(target_decl) {
                let lp_empty = thm_obj
                    .get("levelParams")
                    .and_then(Value::as_array)
                    .is_some_and(Vec::is_empty);
                if !lp_empty {
                    return Err(VerifierError::InvalidConfig(
                        format!(
                            "NDJSON_TARGET_UNIV_POLY: '{target_decl}' must have empty levelParams"
                        )
                        .into(),
                    ));
                }
                if let Some(expected) = expected_type_const {
                    let type_ok = thm_obj
                        .get("type")
                        .and_then(Value::as_u64)
                        .and_then(|type_id| const_exprs.get(&type_id))
                        .is_some_and(|&(type_name_id, us_len)| {
                            us_len == 0
                                && names.get(&type_name_id).map(|(s, _)| s.as_ref())
                                    == Some(expected)
                        });
                    if !type_ok {
                        return Err(VerifierError::InvalidConfig(
                            format!(
                                "NDJSON_TARGET_TYPE_MISMATCH: '{target_decl}' type is not non-polymorphic '{expected}'"
                            )
                            .into(),
                        ));
                    }
                }
                target_found = true;
            }
        }
    }

    if target_found {
        if let Some(expected) = expected_type_const {
            if !expected_type_def_seen {
                return Err(VerifierError::InvalidConfig(
                    format!(
                        "NDJSON_TARGET_TYPE_DEF_MISSING: '{expected}' was not exported as 'def'"
                    )
                    .into(),
                ));
            }
        }
    }

    if record_lines < 20 {
        return Ok((false, axioms_found.into_boxed_slice()));
    }
    Ok((target_found, axioms_found.into_boxed_slice()))
}

fn fail_triple(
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
        conron,
        nanoda_passed: false,
        nanoda_declarations: 0,
        nanoda_bin_sha256: nanoda_sha,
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
    leanexport_bin: std::path::PathBuf,
    conron_bin: std::path::PathBuf,
    nanoda_bin: std::path::PathBuf,
}

fn resolve_toolchain_bins(policy: &SandboxPolicy) -> Result<ToolchainBins<'_>, VerifierError> {
    let bin_dir = policy.lean_bin.parent().ok_or_else(|| {
        VerifierError::PreflightFailed("lean binary has no parent directory".into())
    })?;
    Ok(ToolchainBins {
        bin_dir,
        leanexport_bin: bin_dir.join("leanexport"),
        conron_bin: bin_dir.join("con-ron"),
        nanoda_bin: bin_dir.join("nanoda_bin"),
    })
}

struct TripleKernelTarget<'a> {
    module_name: &'a str,
    export_target: &'a str,
    expected_type_const: &'a str,
    axiom_profile: AxiomProfile,
}

/// Runs `leanexport` + strict typed NDJSON audit + `con-ron` + `nanoda_bin` directly on
/// pre-compiled `.olean` artifacts in `scratch_dir`, with pre/post SHA-256 parity across
/// `lean`, `leanexport`, `con-ron`, and `nanoda_bin`.
pub fn run_triple_kernel_on_scratch(
    scratch_dir: &Path,
    module_name: &str,
    export_target: &str,
    expected_type_const: &str,
    axiom_profile: AxiomProfile,
    policy: &SandboxPolicy,
    extra_forbidden_markers: &[Box<str>],
) -> Result<TripleKernelReport, VerifierError> {
    let bins = resolve_toolchain_bins(policy)?;
    let target = TripleKernelTarget {
        module_name,
        export_target,
        expected_type_const,
        axiom_profile,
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
        return Ok(fail_triple(conron_sha_pre, nanoda_sha_pre, t0, &msg));
    }

    let export_bytes = fs::metadata(&export_p).map_or(0, |m| m.len());
    if export_bytes < MIN_EXPORT_BYTES {
        return Ok(fail_triple(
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
            return Ok(fail_triple(conron_sha_pre, nanoda_sha_pre, t0, &msg));
        }
    };
    if !target_present {
        return Ok(fail_triple(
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
    let cr_decls = parse_conron_accepted_declarations(&cr_out, MIN_ACCEPTED_DECLS);
    let cr_passed = cr_res.exit_code == Some(0) && !cr_res.timed_out && cr_decls.is_some();
    let cr_reason = (!cr_passed).then(|| {
        let diag = sanitize_diagnostics(&cr_out, scratch_dir, extra_forbidden_markers);
        format!("CONRON_REJECTED(code={:?}): {diag}", cr_res.exit_code).into_boxed_str()
    });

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
    let n_decls = parse_nanoda_checked_declarations(&n_out, MIN_ACCEPTED_DECLS);
    let n_passed = n_res.exit_code == Some(0) && !n_res.timed_out && n_decls.is_some();
    let n_reason = (!n_passed).then(|| {
        let diag = sanitize_diagnostics(&n_out, scratch_dir, extra_forbidden_markers);
        format!("NANODA_REJECTED(code={:?}): {diag}", n_res.exit_code).into_boxed_str()
    });

    let lean_sha_post = sha256_file_safe(&policy.lean_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let export_bin_sha_post = sha256_file_safe(&bins.leanexport_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let conron_sha_post = sha256_file_safe(&bins.conron_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    let nanoda_sha_post = sha256_file_safe(&bins.nanoda_bin, MAX_TOOLCHAIN_BIN_BYTES)?;
    if lean_sha_pre != lean_sha_post
        || export_bin_sha_pre != export_bin_sha_post
        || conron_sha_pre != conron_sha_post
        || nanoda_sha_pre != nanoda_sha_post
    {
        return Err(VerifierError::ImmutableViolation(
            "TOOLCHAIN_BINARY_DRIFT: checker binary mutated during triple-kernel audit".into(),
        ));
    }

    let wall_ms = t0.elapsed().as_millis() as u64;
    let passed = cr_passed && n_passed;
    let combined_reason = match (cr_reason.as_deref(), n_reason.as_deref()) {
        (Some(c), Some(n)) => Some(format!("con-ron: {c} | nanoda: {n}").into_boxed_str()),
        (Some(c), None) => Some(format!("con-ron: {c}").into_boxed_str()),
        (None, Some(n)) => Some(format!("nanoda: {n}").into_boxed_str()),
        (None, None) => None,
    };

    Ok(TripleKernelReport {
        passed,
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
        nanoda_passed: n_passed,
        nanoda_declarations: n_decls.unwrap_or(0),
        nanoda_bin_sha256: nanoda_sha_post,
        wall_ms,
        reason: combined_reason,
    })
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
        let mut c_args = base_flags.clone();
        c_args.extend(["-o".to_owned(), olean_name.to_owned(), src_name.to_owned()]);
        let res = run_sandboxed_bin(
            &audit_policy.lean_bin,
            &c_args,
            bins.bin_dir,
            &scratch.path,
            &audit_policy,
            None,
        )?;
        if res.exit_code != Some(0) || res.timed_out {
            let diag = sanitize_diagnostics(
                &format!("{} {}", res.stdout, res.stderr),
                &scratch.path,
                extra_forbidden_markers,
            );
            let msg = format!("TRIPLE_COMPILE_FAIL({src_name}): {diag}");
            return Ok(fail_triple(conron_sha_pre, nanoda_sha_pre, t0, &msg));
        }
    }

    let target = TripleKernelTarget {
        module_name: "ParanoidHarness",
        export_target,
        expected_type_const: EXPECTED_TARGET_TYPE_CONST,
        axiom_profile,
    };
    run_triple_kernel_with_bins(&bins, &scratch.path, &target, &audit_policy, extra_forbidden_markers)
}
