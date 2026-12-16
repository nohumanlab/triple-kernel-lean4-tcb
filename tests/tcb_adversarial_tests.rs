use std::borrow::Cow;
use std::error::Error;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use tempfile::TempDir;
use triple_kernel_lean4_tcb::dlp::scan_dlp_markers;
use triple_kernel_lean4_tcb::error::VerifierError;
use triple_kernel_lean4_tcb::falsifier::{run_falsifier, BoundCheckSpec};
use triple_kernel_lean4_tcb::harness::{
    build_verify_harness_with_witness_mode, detect_witness_valid_binding,
    parse_and_validate_axioms, AxiomProfile, WitnessValidBinding,
};
use triple_kernel_lean4_tcb::lexer::{scan_candidate_proof, ToolchainTier};
use triple_kernel_lean4_tcb::runner::{
    run_redteam_manifest, verify_candidate, verify_suite_manifest, VerifierConfig,
};
use triple_kernel_lean4_tcb::sandbox::{
    resolve_lean_binary, run_sandbox_trampoline, run_sandboxed_bin, validate_lean_paths,
    validate_no_symlink_dir, validate_no_symlink_ro_path, validate_system_root_executable,
    CmdResult, SandboxIsolation, SandboxPolicy, MAX_RLIMIT_NOFILE, MAX_TIMEOUT_MS,
    MIN_RLIMIT_NOFILE, MIN_TIMEOUT_MS,
};
use triple_kernel_lean4_tcb::sha256::{open_regular_file_safe, sha256_hex};
use triple_kernel_lean4_tcb::silicon_gate::verify_silicon_manifest;
use triple_kernel_lean4_tcb::tokenizer::{
    extract_witness_from_tokens, tokenize_lean4, LexToken,
};
use triple_kernel_lean4_tcb::triple_kernel::{
    audit_ndjson_export_stream, audit_ndjson_export_stream_bounded,
    audit_ndjson_export_stream_typed, classify_kernel_verdict, evaluate_kernel_policy,
    extract_lean_compile_excerpt, parse_conleche_accepted_declarations,
    parse_conron_accepted_declarations, parse_nanoda_checked_declarations, KernelPolicy,
    KernelVerdict, DEFAULT_MAX_NAME_HEAP_BYTES, MAX_COMPILE_DIAG_BYTES, MAX_NAME_HEAP_BYTES,
    MAX_NDJSON_LINE_BYTES, MAX_NDJSON_RECORD_LINES, MIN_CONLECHE_ACCEPTED_DECLS,
    MIN_CONRON_ACCEPTED_DECLS, MIN_NAME_HEAP_BYTES, MIN_NANODA_CHECKED_DECLS,
    MIN_NDJSON_LINE_BYTES, MIN_NDJSON_RECORD_LINES,
};

#[test]
fn sha256_matches_nist_fips180_4_vectors() {
    assert_eq!(
        sha256_hex(b"").as_ref(),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc").as_ref(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn safe_io_rejects_parent_traversal_and_symlinks() -> Result<(), Box<dyn Error>> {
    let err = open_regular_file_safe(Path::new("/tmp/../etc/passwd"), 4096);
    assert!(err.is_err());

    #[cfg(unix)]
    {
        let td = TempDir::new()?;
        let real = td.path().join("real.lean");
        let link = td.path().join("link.lean");
        fs::write(&real, "import Spec\n")?;
        std::os::unix::fs::symlink(&real, &link)?;
        assert!(open_regular_file_safe(&real, 4096).is_ok());
        assert!(open_regular_file_safe(&link, 4096).is_err());
    }
    Ok(())
}

#[test]
fn dlp_blocks_zero_width_obfuscated_secret_and_custom_markers() {
    let obfuscated = "import Spec\n-- sk-ant-\u{200B}api03-synthetic\n";
    assert!(scan_dlp_markers("candidate", obfuscated, &[]).is_err());

    let custom = vec![Box::<str>::from("INTERNAL_SECRET_CANARY")];
    assert!(scan_dlp_markers("candidate", "INTERNAL_\u{2060}SECRET_CANARY", &custom).is_err());
    assert!(scan_dlp_markers("candidate", "theorem solution : True := trivial", &custom).is_ok());
}

#[test]
fn static_lexer_blocks_sorry_guillemet_attribute_and_late_import() {
    let guillemet = "import Spec\nnamespace CandidateProof\ntheorem solution := «sorry»\nend CandidateProof\n";
    let rep = scan_candidate_proof(guillemet, ToolchainTier::TierACore, &[]);
    assert!(!rep.passed);

    let bad_attr = "import Spec\nnamespace CandidateProof\n@[implemented_by foo]\ntheorem solution : True := trivial\nend CandidateProof\n";
    assert!(!scan_candidate_proof(bad_attr, ToolchainTier::TierACore, &[]).passed);

    let late_import = "namespace CandidateProof\nimport Spec\ntheorem solution : True := trivial\nend CandidateProof\n";
    assert!(!scan_candidate_proof(late_import, ToolchainTier::TierACore, &[]).passed);

    let shadow_spec = "import Spec\nnamespace Spec\ndef TargetStatement := True\nend Spec\nnamespace CandidateProof\ntheorem solution : True := trivial\nend CandidateProof\n";
    assert!(!scan_candidate_proof(shadow_spec, ToolchainTier::TierACore, &[]).passed);
}

#[test]
fn falsifier_enforces_header_parity_and_combinatorics_bounds() {
    let valid_golomb = "import Spec\n-- NHL_WITNESS_JSON: [0, 1, 4, 6]\nnamespace CandidateProof\ndef witness : List Nat := [0, 1, 4, 6]\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n";
    let spec = BoundCheckSpec::GolombRuler {
        min_marks: 4,
        max_span: 6,
    };
    let ok = run_falsifier(&spec, Some("[0, 1, 4, 6]"), valid_golomb);
    assert!(ok.passed);

    let spoofed = run_falsifier(&spec, Some("[0, 1, 4, 5]"), valid_golomb);
    assert!(!spoofed.passed);

    let colliding_src = "import Spec\n-- NHL_WITNESS_JSON: [0, 1, 2, 4]\nnamespace CandidateProof\ndef witness : List Nat := [0, 1, 2, 4]\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n";
    let collision = run_falsifier(&spec, Some("[0, 1, 2, 4]"), colliding_src);
    assert!(!collision.passed);
    assert!(collision
        .counterexample
        .as_deref()
        .unwrap_or("")
        .contains("GOLOMB_COLLISION"));
}

#[test]
fn harness_blocks_signature_hijack_and_disallowed_classical_axiom() -> Result<(), Box<dyn Error>> {
    let (ident, code) = build_verify_harness_with_witness_mode(
        "deadbeef12345678",
        Some(&[0, 1, 4, 6]),
        WitnessValidBinding::DirectRfl,
    );
    assert!(ident.starts_with("_nhl_checked_"));
    assert!(code.contains("Spec.ValidWitness CandidateProof.witness = true := rfl"));
    assert!(code.contains("And.left (And.intro (@CandidateProof.solution)"));

    let decoy = "-- theorem witness_valid : Spec.ValidWitness witness = true := rfl\n";
    assert_eq!(detect_witness_valid_binding(decoy)?, WitnessValidBinding::DirectRfl);

    let classical_stdout = format!(
        "theorem {ident} : Spec.TargetStatement := CandidateProof.solution\n\
         '{ident}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    );
    assert!(
        !parse_and_validate_axioms(&classical_stdout, &ident, AxiomProfile::Constructive).passed
    );
    assert!(parse_and_validate_axioms(&classical_stdout, &ident, AxiomProfile::Classical).passed);

    let hijacked_stdout = format!(
        "theorem {ident} : True := trivial\n\
         '{ident}' does not depend on any axioms\n"
    );
    assert!(
        !parse_and_validate_axioms(&hijacked_stdout, &ident, AxiomProfile::Constructive).passed
    );
    Ok(())
}

#[test]
fn triple_kernel_ndjson_audit_and_checker_parsers_enforce_bounds() -> Result<(), Box<dyn Error>> {
    assert_eq!(
        parse_conron_accepted_declarations("con-ron: accepted 1313 declarations (--verified)\n", 15),
        Some(1313)
    );
    assert_eq!(
        parse_conron_accepted_declarations("con-ron: accepted 3 declarations (--verified)\n", 15),
        None
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            "Checked 1479 declarations with no typechecker errors in 12ms\n",
            15
        ),
        Some(1479)
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            "Checked environment headers...\nChecked 1479 declarations with no typechecker errors in 12ms\n",
            15
        ),
        Some(1479)
    );
    assert_eq!(
        parse_conron_accepted_declarations(
            "con-ron: accepted 15 declarations (--verified)\ncon-ron: accepted 16 declarations (--verified)\n",
            5
        ),
        None
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            "Checked 15 declarations with no typechecker errors (bogus)\n",
            5
        ),
        None
    );

    let td = TempDir::new()?;
    let ndjson = td.path().join("unsafe.ndjson");
    let body = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n\
                {\"def\":{\"name\":1,\"isUnsafe\":true}}\n";
    fs::write(&ndjson, body)?;
    let err = audit_ndjson_export_stream(
        &ndjson,
        "ParanoidHarness.goal_checked",
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    );
    assert!(err.is_err());
    Ok(())
}

#[test]
fn silicon_false_green_manifest_catches_all_10_and_passes_2_controls() -> Result<(), Box<dyn Error>>
{
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("suites/silicon_false_green_10/false_green_manifest.json");
    let report = verify_silicon_manifest(&manifest)?;
    assert_eq!(report.false_greens_expected, 10);
    assert_eq!(report.false_greens_caught, 10);
    assert_eq!(report.controls_expected, 2);
    assert_eq!(report.controls_passed, 2);
    assert!(report.all_expectations_matched);
    Ok(())
}

#[test]
fn zero_copy_tokenizer_handles_utf8_nested_comments_witness_and_malformed_inputs() {
    let src = "\
        import Spec\n\
        -- NHL_WITNESS_JSON: [-42, 0, 1000]\n\
        /- outer /- nested UTF-8 ∀x ∈ ℕ -/ comment -/\n\
        namespace CandidateProof\n\
        def witness : List Int := [-42, 0, 1_000]\n\
        def ch1 : Char := '\\x41'\n\
        def ch2 : Char := '\\u0042'\n\
        theorem solution : Spec.TargetStatement := trivial\n\
        end CandidateProof\n";
    let mut reasons = Vec::new();
    let mut witness_json = None;
    let tokens = tokenize_lean4(src, &mut reasons, &mut witness_json);
    assert!(reasons.is_empty(), "unexpected lex reasons: {reasons:?}");
    assert_eq!(witness_json.as_deref(), Some("[-42, 0, 1000]"));
    assert!(matches!(
        tokens.first(),
        Some(LexToken::Ident { raw: Cow::Borrowed("import"), had_guillemet: false })
    ));
    let extracted = extract_witness_from_tokens(&tokens, &mut reasons);
    assert_eq!(extracted.as_deref(), Some(&[-42_i64, 0, 1000][..]));

    let mut bad_reasons = Vec::new();
    let mut unused = None;
    let _ = tokenize_lean4("def x := \"unclosed\\", &mut bad_reasons, &mut unused);
    assert!(bad_reasons.iter().any(|r| r.contains("LEX_UNCLOSED_STRING")));

    let mut bad_comment = Vec::new();
    let _ = tokenize_lean4("/- /- unclosed -/", &mut bad_comment, &mut unused);
    assert!(bad_comment
        .iter()
        .any(|r| r.contains("LEX_UNCLOSED_BLOCK_COMMENT")));

    let mut interp = Vec::new();
    let _ = tokenize_lean4("def x := s!\"hi\"", &mut interp, &mut unused);
    assert!(interp
        .iter()
        .any(|r| r.contains("STATIC_INTERPOLATED_STRING_BLOCK")));
}

#[test]
fn ndjson_type_audit_enforces_target_type_level_params_and_def_origin() -> Result<(), Box<dyn Error>>
{
    let td = TempDir::new()?;

    // 1) Reject thm whose type resolves to `True` instead of `Spec.TargetStatement`.
    let bad_type_p = td.path().join("bad_type.ndjson");
    let bad_type = "\
        {\"in\":1,\"str\":{\"pre\":0,\"str\":\"True\"}}\n\
        {\"in\":2,\"str\":{\"pre\":0,\"str\":\"Spec\"}}\n\
        {\"in\":3,\"str\":{\"pre\":2,\"str\":\"TargetStatement\"}}\n\
        {\"in\":4,\"str\":{\"pre\":0,\"str\":\"_nhl_checked_0000\"}}\n\
        {\"const\":{\"name\":1,\"us\":[]},\"ie\":10}\n\
        {\"def\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":10}}\n\
        {\"thm\":{\"name\":4,\"levelParams\":[],\"type\":10,\"value\":10}}\n";
    fs::write(&bad_type_p, bad_type)?;
    let err = audit_ndjson_export_stream_typed(
        &bad_type_p,
        "_nhl_checked_0000",
        Some("Spec.TargetStatement"),
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    )
    .unwrap_err();
    assert!(err.to_string().contains("NDJSON_TARGET_TYPE_MISMATCH"));

    // 2) Reject thm with non-empty levelParams.
    let poly_p = td.path().join("poly.ndjson");
    let poly = "\
        {\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n\
        {\"in\":2,\"str\":{\"pre\":0,\"str\":\"Spec\"}}\n\
        {\"in\":3,\"str\":{\"pre\":2,\"str\":\"TargetStatement\"}}\n\
        {\"in\":4,\"str\":{\"pre\":0,\"str\":\"_nhl_checked_0000\"}}\n\
        {\"const\":{\"name\":3,\"us\":[]},\"ie\":10}\n\
        {\"def\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":10}}\n\
        {\"thm\":{\"name\":4,\"levelParams\":[1],\"type\":10,\"value\":10}}\n";
    fs::write(&poly_p, poly)?;
    let err = audit_ndjson_export_stream_typed(
        &poly_p,
        "_nhl_checked_0000",
        Some("Spec.TargetStatement"),
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    )
    .unwrap_err();
    assert!(err.to_string().contains("NDJSON_TARGET_UNIV_POLY"));

    // 3) Reject Spec.TargetStatement declared as axiom.
    let ax_spec_p = td.path().join("ax_spec.ndjson");
    let ax_spec = "\
        {\"in\":2,\"str\":{\"pre\":0,\"str\":\"Spec\"}}\n\
        {\"in\":3,\"str\":{\"pre\":2,\"str\":\"TargetStatement\"}}\n\
        {\"in\":4,\"str\":{\"pre\":0,\"str\":\"_nhl_checked_0000\"}}\n\
        {\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}\n\
        {\"const\":{\"name\":3,\"us\":[]},\"ie\":10}\n\
        {\"thm\":{\"name\":4,\"levelParams\":[],\"type\":10,\"value\":10}}\n";
    fs::write(&ax_spec_p, ax_spec)?;
    assert!(audit_ndjson_export_stream_typed(
        &ax_spec_p,
        "_nhl_checked_0000",
        Some("Spec.TargetStatement"),
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    )
    .is_err());

    // 4) Reject thm with isUnsafe: true.
    let unsafe_thm_p = td.path().join("unsafe_thm.ndjson");
    let unsafe_thm = "\
        {\"in\":4,\"str\":{\"pre\":0,\"str\":\"_nhl_checked_0000\"}}\n\
        {\"thm\":{\"isUnsafe\":true,\"levelParams\":[],\"name\":4,\"type\":0,\"value\":0}}\n";
    fs::write(&unsafe_thm_p, unsafe_thm)?;
    let err = audit_ndjson_export_stream_typed(
        &unsafe_thm_p,
        "_nhl_checked_0000",
        Some("Spec.TargetStatement"),
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    )
    .unwrap_err();
    assert!(err.to_string().contains("NDJSON_UNSAFE_DECL"));

    // 5) Accept valid non-polymorphic Spec.TargetStatement def + const type (>= 20 records).
    let ok_p = td.path().join("valid.ndjson");
    let mut ok_body = String::from(
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}\n\
         {\"in\":1,\"str\":{\"pre\":0,\"str\":\"Spec\"}}\n\
         {\"in\":2,\"str\":{\"pre\":1,\"str\":\"TargetStatement\"}}\n\
         {\"in\":3,\"str\":{\"pre\":0,\"str\":\"_nhl_checked_0000\"}}\n\
         {\"ie\":1,\"sort\":0}\n",
    );
    for idx in 10..26 {
        ok_body.push_str(&format!("{{\"in\":{idx},\"str\":{{\"pre\":0,\"str\":\"p{idx}\"}}}}\n"));
    }
    ok_body.push_str(
        "{\"const\":{\"name\":2,\"us\":[]},\"ie\":20}\n\
         {\"def\":{\"name\":2,\"levelParams\":[],\"safety\":\"safe\",\"type\":1,\"value\":1}}\n\
         {\"thm\":{\"name\":3,\"levelParams\":[],\"type\":20,\"value\":20}}\n",
    );
    fs::write(&ok_p, ok_body)?;
    let (present, axioms) = audit_ndjson_export_stream_typed(
        &ok_p,
        "_nhl_checked_0000",
        Some("Spec.TargetStatement"),
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
    )?;
    assert!(present);
    assert!(axioms.is_empty());
    Ok(())
}

/// Test-only ordered non-symlink POSIX shell paths (prod harness only runs Lean/checkers).
#[cfg(unix)]
const POSIX_SHELL_CANDIDATES: &[&str] = &[
    "/usr/bin/dash",
    "/usr/bin/bash",
    "/bin/dash",
    "/bin/bash",
    "/bin/sh",
];

#[cfg(unix)]
const POSIX_SHELL_ERR: &str =
    "NO_NON_SYMLINK_POSIX_SHELL: fail-closed (will not silently skip sandbox tests)";

#[cfg(target_os = "linux")]
const POSIX_READ_FILE_SCRIPT: &str =
    "{ while IFS= read -r line; do printf '%s\\n' \"$line\"; done; if [ -n \"$line\" ]; then printf '%s' \"$line\"; fi; } < \"$1\"";

#[cfg(target_os = "linux")]
const POSIX_TRUNCATE_FILE_SCRIPT: &str = ": > \"$1\"";

#[cfg(target_os = "linux")]
const POSIX_PRINT_LEAN_PATH_SCRIPT: &str = "printf 'LEAN_PATH=%s\\n' \"$LEAN_PATH\"";

#[cfg(unix)]
const POSIX_EXIT_ZERO_SCRIPT: &str = "exit 0";

/// Resolves a verified root-owned, non-symlink POSIX shell whose root directory passes
/// `validate_no_symlink_dir`; `run_sandboxed_bin` re-validates `bin` before execution.
#[cfg(unix)]
fn resolve_non_symlink_shell_from(candidates: &[&str]) -> Result<PathBuf, VerifierError> {
    for cand in candidates {
        let Ok(verified) = validate_system_root_executable(Path::new(cand)) else {
            continue;
        };
        if verified
            .parent()
            .and_then(Path::parent)
            .is_some_and(|root| validate_no_symlink_dir(root, "toolchain_root").is_ok())
        {
            return Ok(verified);
        }
    }
    Err(VerifierError::PreflightFailed(POSIX_SHELL_ERR.into()))
}

#[cfg(unix)]
fn resolve_non_symlink_shell() -> Result<PathBuf, VerifierError> {
    resolve_non_symlink_shell_from(POSIX_SHELL_CANDIDATES)
}

#[cfg(unix)]
fn run_shell_script(
    shell_bin: &Path,
    script: &str,
    arg: Option<&OsStr>,
    scratch_dir: &Path,
    policy: &SandboxPolicy,
) -> Result<CmdResult, VerifierError> {
    let shell_dir = shell_bin.parent().ok_or_else(|| {
        VerifierError::PreflightFailed("missing shell parent dir".into())
    })?;
    let mut args = vec![OsStr::new("-c"), OsStr::new(script)];
    if let Some(a) = arg {
        args.push(OsStr::new("_"));
        args.push(a);
    }
    run_sandboxed_bin(shell_bin, &args, shell_dir, scratch_dir, policy, None)
}

#[cfg(target_os = "linux")]
#[test]
fn landlock_strict_blocks_sibling_read_and_allows_scratch() -> Result<(), Box<dyn Error>> {
    // Ensure Cargo builds the binary target used as the __sandbox-exec trampoline.
    let _trampoline_bin = Path::new(env!("CARGO_BIN_EXE_triple-kernel-lean4-tcb"));

    let shell = resolve_non_symlink_shell()?;
    let scratch_td = TempDir::new()?;
    let outside_td = TempDir::new()?;
    let allowed_file = scratch_td.path().join("allowed.txt");
    let sibling_file = outside_td.path().join("secret.txt");
    fs::write(&allowed_file, "inside_ok\n")?;
    fs::write(&sibling_file, "outside_secret\n")?;

    let mut policy = SandboxPolicy::with_lean_bin(shell.clone());
    policy.serialize_workers = false;
    policy.rlimit_as_bytes = 2 * 1024 * 1024 * 1024;
    policy.rlimit_fsize_bytes = 16 * 1024 * 1024;
    policy.rlimit_nofile = 128;
    policy.sandbox_isolation = SandboxIsolation::Strict;
    policy.timeout_ms = 5_000;

    let ok_res = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(allowed_file.as_os_str()),
        scratch_td.path(),
        &policy,
    )?;
    assert_eq!(ok_res.exit_code, Some(0), "stderr: {}", ok_res.stderr);
    assert_eq!(ok_res.stdout, "inside_ok\n");

    let empty_file = scratch_td.path().join("empty.txt");
    fs::write(&empty_file, "")?;
    let empty_res = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(empty_file.as_os_str()),
        scratch_td.path(),
        &policy,
    )?;
    assert_eq!(empty_res.exit_code, Some(0), "stderr: {}", empty_res.stderr);
    assert_eq!(empty_res.stdout, "");

    let no_nl_file = scratch_td.path().join("no_nl.txt");
    fs::write(&no_nl_file, "no_nl")?;
    let no_nl_res = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(no_nl_file.as_os_str()),
        scratch_td.path(),
        &policy,
    )?;
    assert_eq!(no_nl_res.exit_code, Some(0), "stderr: {}", no_nl_res.stderr);
    assert_eq!(no_nl_res.stdout, "no_nl");

    let denied_res = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(sibling_file.as_os_str()),
        scratch_td.path(),
        &policy,
    )?;
    assert_ne!(denied_res.exit_code, Some(0));
    assert!(
        denied_res.stderr.contains("Permission denied"),
        "expected Permission denied, got stderr: {}",
        denied_res.stderr
    );

    // Extra RO path allows read, blocks write, and missing extra RO path fails closed via exit code 78.
    let mut ro_policy = policy.clone();
    ro_policy.extra_ro_paths.push(sibling_file.clone());
    let ro_read = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(sibling_file.as_os_str()),
        scratch_td.path(),
        &ro_policy,
    )?;
    assert_eq!(ro_read.exit_code, Some(0), "stderr: {}", ro_read.stderr);
    assert_eq!(ro_read.stdout, "outside_secret\n");

    let ro_write_denied = run_shell_script(
        &shell,
        POSIX_TRUNCATE_FILE_SCRIPT,
        Some(sibling_file.as_os_str()),
        scratch_td.path(),
        &ro_policy,
    )?;
    assert_ne!(ro_write_denied.exit_code, Some(0));
    assert!(
        ro_write_denied.stderr.contains("Permission denied"),
        "expected Permission denied on RO write, got stderr: {}",
        ro_write_denied.stderr
    );

    let mut missing_ro_policy = policy;
    missing_ro_policy
        .extra_ro_paths
        .push(outside_td.path().join("does_not_exist.txt"));
    let preflight_err = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(allowed_file.as_os_str()),
        scratch_td.path(),
        &missing_ro_policy,
    )
    .unwrap_err();
    assert!(preflight_err.to_string().contains("LANDLOCK_RO_MISSING"));

    // Trampoline argument validation covers missing flags cleanly.
    assert!(run_sandbox_trampoline(&[]).is_err());
    assert!(run_sandbox_trampoline(&["--rw".into(), "/tmp".into()]).is_err());
    assert!(
        run_sandbox_trampoline(&["--rw".into(), "/tmp".into(), "--mode".into(), "strict".into()])
            .is_err()
    );
    Ok(())
}

#[test]
fn c04_sandbox_and_ndjson_bounds_reject_zero_and_extreme_values() -> Result<(), Box<dyn Error>> {
    let mut policy = SandboxPolicy::with_lean_bin(Path::new("/usr/bin/env").to_path_buf());
    assert!(policy.validate_bounds().is_ok());

    // Exact finite boundaries for timeout_ms and rlimit_nofile succeed.
    policy.timeout_ms = MIN_TIMEOUT_MS;
    policy.rlimit_nofile = MIN_RLIMIT_NOFILE;
    assert!(policy.validate_bounds().is_ok());
    policy.timeout_ms = MAX_TIMEOUT_MS;
    policy.rlimit_nofile = MAX_RLIMIT_NOFILE;
    assert!(policy.validate_bounds().is_ok());

    // Zero and extreme edge values must be rejected explicitly.
    for bad_timeout in [0_u64, MIN_TIMEOUT_MS - 1, MAX_TIMEOUT_MS + 1, u64::MAX] {
        let mut p = policy.clone();
        p.timeout_ms = bad_timeout;
        assert!(p.validate_bounds().is_err(), "expected err for timeout={bad_timeout}");
    }
    for bad_nofile in [0_u64, MIN_RLIMIT_NOFILE - 1, MAX_RLIMIT_NOFILE + 1, u64::MAX] {
        let mut p = policy.clone();
        p.rlimit_nofile = bad_nofile;
        assert!(p.validate_bounds().is_err(), "expected err for nofile={bad_nofile}");
    }
    for bad_as in [0_u64, 1024, u64::MAX] {
        let mut p = policy.clone();
        p.rlimit_as_bytes = bad_as;
        assert!(p.validate_bounds().is_err(), "expected err for as={bad_as}");
    }
    for bad_fsize in [0_u64, 512, u64::MAX] {
        let mut p = policy.clone();
        p.rlimit_fsize_bytes = bad_fsize;
        assert!(p.validate_bounds().is_err(), "expected err for fsize={bad_fsize}");
    }
    for bad_nproc in [Some(0_u64), Some(u64::MAX)] {
        let mut p = policy.clone();
        p.rlimit_nproc = bad_nproc;
        assert!(p.validate_bounds().is_err(), "expected err for nproc={bad_nproc:?}");
    }

    // NDJSON bounds validation (zero and extreme values rejected).
    let td = TempDir::new()?;
    let ndjson_p = td.path().join("sample.ndjson");
    let mut lines = String::new();
    for i in 1..=25 {
        lines.push_str(&format!("{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"n{i}\"}}}}\n"));
    }
    fs::write(&ndjson_p, &lines)?;

    for bad_heap in [0_usize, MIN_NAME_HEAP_BYTES - 1, MAX_NAME_HEAP_BYTES + 1, usize::MAX] {
        assert!(audit_ndjson_export_stream_bounded(
            &ndjson_p,
            "_nhl_checked_0000",
            None,
            AxiomProfile::Constructive,
            bad_heap,
            MAX_NDJSON_LINE_BYTES,
            MAX_NDJSON_RECORD_LINES,
        )
        .is_err());
    }
    for bad_line in [0_usize, MIN_NDJSON_LINE_BYTES - 1, MAX_NDJSON_LINE_BYTES + 1, usize::MAX] {
        assert!(audit_ndjson_export_stream_bounded(
            &ndjson_p,
            "_nhl_checked_0000",
            None,
            AxiomProfile::Constructive,
            DEFAULT_MAX_NAME_HEAP_BYTES,
            bad_line,
            MAX_NDJSON_RECORD_LINES,
        )
        .is_err());
    }
    for bad_recs in [0_u64, MIN_NDJSON_RECORD_LINES - 1, MAX_NDJSON_RECORD_LINES + 1, u64::MAX] {
        assert!(audit_ndjson_export_stream_bounded(
            &ndjson_p,
            "_nhl_checked_0000",
            None,
            AxiomProfile::Constructive,
            DEFAULT_MAX_NAME_HEAP_BYTES,
            MAX_NDJSON_LINE_BYTES,
            bad_recs,
        )
        .is_err());
    }

    // Exceeding record cap fails closed with NDJSON_RECORD_CAP_EXCEEDED.
    let err_rec = audit_ndjson_export_stream_bounded(
        &ndjson_p,
        "_nhl_checked_0000",
        None,
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
        MAX_NDJSON_LINE_BYTES,
        MIN_NDJSON_RECORD_LINES,
    )
    .unwrap_err();
    assert!(err_rec.to_string().contains("NDJSON_RECORD_CAP_EXCEEDED"));

    // Exceeding line byte cap fails closed with NDJSON_LINE_TOO_LARGE.
    let long_p = td.path().join("long_line.ndjson");
    let long_str = "a".repeat(MIN_NDJSON_LINE_BYTES + 32);
    fs::write(&long_p, format!("{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{long_str}\"}}}}\n"))?;
    let err_line = audit_ndjson_export_stream_bounded(
        &long_p,
        "_nhl_checked_0000",
        None,
        AxiomProfile::Constructive,
        DEFAULT_MAX_NAME_HEAP_BYTES,
        MIN_NDJSON_LINE_BYTES,
        MAX_NDJSON_RECORD_LINES,
    )
    .unwrap_err();
    assert!(err_line.to_string().contains("NDJSON_LINE_TOO_LARGE"));
    Ok(())
}

#[cfg(unix)]
#[test]
fn a04_rejects_symlinks_and_parent_traversal_in_scratch_and_extra_ro() -> Result<(), Box<dyn Error>>
{
    use std::os::unix::fs::symlink;

    let td = TempDir::new()?;
    let real_dir = td.path().join("real_dir");
    fs::create_dir(&real_dir)?;
    let real_file = real_dir.join("data.txt");
    fs::write(&real_file, "ok\n")?;

    let sym_dir = td.path().join("sym_dir");
    symlink(&real_dir, &sym_dir)?;
    let sym_file = td.path().join("sym_file.txt");
    symlink(&real_file, &sym_file)?;
    let broken_sym = td.path().join("broken_sym.txt");
    symlink(td.path().join("nonexistent_target"), &broken_sym)?;

    // Direct symlink and symlink-parent scratch_dir must be rejected.
    assert!(validate_no_symlink_dir(&sym_dir, "scratch_dir").is_err());
    let nested_under_sym = sym_dir.join("sub");
    fs::create_dir_all(real_dir.join("sub"))?;
    assert!(validate_no_symlink_dir(&nested_under_sym, "scratch_dir").is_err());
    assert!(validate_no_symlink_dir(&td.path().join("real_dir/../real_dir"), "scratch_dir").is_err());

    // Direct symlink, symlink-parent, dangling symlink, and '..' in extra_ro_paths must be rejected.
    assert!(validate_no_symlink_ro_path(&sym_file, true).is_err());
    assert!(validate_no_symlink_ro_path(&sym_dir.join("data.txt"), true).is_err());
    assert!(validate_no_symlink_ro_path(&broken_sym, true).is_err());
    assert!(validate_no_symlink_ro_path(&real_dir.join("../real_dir/data.txt"), true).is_err());

    // End-to-end run_sandboxed_bin also rejects symlink scratch_dir, symlink extra_ro_paths, and symlink bin.
    let shell = resolve_non_symlink_shell()?;
    let mut policy = SandboxPolicy::with_lean_bin(shell.clone());
    policy.serialize_workers = false;
    policy.sandbox_isolation = SandboxIsolation::RlimitOnly;
    let err_scratch = run_shell_script(
        &shell,
        POSIX_EXIT_ZERO_SCRIPT,
        None,
        &sym_dir,
        &policy,
    )
    .unwrap_err();
    assert!(matches!(err_scratch, VerifierError::UnsafeFile { .. }));
    let err_scratch_msg = err_scratch.to_string();
    assert!(
        err_scratch_msg.contains("scratch_dir") && err_scratch_msg.contains("symlink"),
        "unexpected err_scratch: {err_scratch_msg}"
    );

    policy.extra_ro_paths.push(sym_file);
    let err_ro = run_shell_script(
        &shell,
        POSIX_EXIT_ZERO_SCRIPT,
        None,
        &real_dir,
        &policy,
    )
    .unwrap_err();
    assert!(matches!(err_ro, VerifierError::UnsafeFile { .. }));
    let err_ro_msg = err_ro.to_string();
    assert!(
        err_ro_msg.contains("extra_ro_paths") && err_ro_msg.contains("symlink"),
        "unexpected err_ro: {err_ro_msg}"
    );

    let sym_exec = td.path().join("sym_shell");
    symlink(&shell, &sym_exec)?;
    let mut clean_policy = SandboxPolicy::with_lean_bin(shell.clone());
    clean_policy.serialize_workers = false;
    clean_policy.sandbox_isolation = SandboxIsolation::RlimitOnly;
    let err_exec = run_shell_script(
        &sym_exec,
        POSIX_EXIT_ZERO_SCRIPT,
        None,
        &real_dir,
        &clean_policy,
    )
    .unwrap_err();
    assert!(
        matches!(&err_exec, VerifierError::UnsafeFile { path, reason } if path == &sym_exec && reason.contains("symlink")),
        "unexpected err_exec: {err_exec}"
    );
    let sym_exec_str = sym_exec.to_string_lossy().into_owned();
    assert!(matches!(
        resolve_non_symlink_shell_from(&[sym_exec_str.as_str()]),
        Err(VerifierError::PreflightFailed(_))
    ));
    assert!(matches!(
        resolve_non_symlink_shell_from(&[]),
        Err(VerifierError::PreflightFailed(_))
    ));
    let missing_path = td.path().join("does_not_exist_shell");
    let missing_str = missing_path.to_string_lossy();
    assert!(matches!(
        resolve_non_symlink_shell_from(&[missing_str.as_ref()]),
        Err(VerifierError::PreflightFailed(_))
    ));
    Ok(())
}

#[test]
fn a14_extracts_bounded_sanitized_lean_compile_excerpt() -> Result<(), Box<dyn Error>> {
    let scratch = TempDir::new()?;
    let raw = format!(
        "{}/CandidateProof.lean:17:4: error: type mismatch\n  Nat\nhas type\n  Bool\n",
        scratch.path().display()
    );
    let excerpt = extract_lean_compile_excerpt(&raw, "CandidateProof.lean", false, scratch.path(), &[]);
    assert!(excerpt.contains("CandidateProof.lean @ 17:4"));
    assert!(excerpt.contains("type mismatch"));
    assert!(!excerpt.contains(&scratch.path().display().to_string()));

    // Oversized UTF-8 output stays strictly bounded.
    let huge = format!(
        "Spec.lean:3:0: error: {}\n",
        "∀".repeat(1000)
    );
    let bounded = extract_lean_compile_excerpt(&huge, "Spec.lean", false, scratch.path(), &[]);
    assert!(bounded.len() <= MAX_COMPILE_DIAG_BYTES);
    assert!(bounded.contains("Spec.lean @ 3:0"));

    // DLP markers are redacted cleanly.
    let secret_err = "CandidateProof.lean:1:0: error: leaked sk-ant-api03-synthetic";
    let redacted =
        extract_lean_compile_excerpt(secret_err, "CandidateProof.lean", false, scratch.path(), &[]);
    assert_eq!(redacted.as_ref(), "[REDACTED_BY_DLP_SCANNER]");

    // Timeout with empty output produces module-tagged message.
    let timeout_msg =
        extract_lean_compile_excerpt("", "ParanoidHarness.lean", true, scratch.path(), &[]);
    assert!(timeout_msg.contains("ParanoidHarness.lean @ timeout"));
    Ok(())
}

#[cfg(unix)]
#[test]
fn c05_c10_prlimit_hardening_and_strict_non_degradation() -> Result<(), Box<dyn Error>> {
    use std::os::unix::fs::{symlink, PermissionsExt};

    assert_eq!(SandboxIsolation::default(), SandboxIsolation::Auto);
    assert_eq!(SandboxIsolation::Strict.mode_label(), "landlock_strict");
    assert_eq!(SandboxIsolation::RlimitOnly.mode_label(), "rlimit_only");

    // /usr/bin/prlimit passes canonical non-symlink, root-owned, non-world-writable validation.
    let prlimit = validate_system_root_executable(Path::new("/usr/bin/prlimit"))?;
    assert_eq!(prlimit, Path::new("/usr/bin/prlimit"));

    // Non-root user binary, world-writable binary, and symlink must fail system-root validation.
    let td = TempDir::new()?;
    let user_bin = td.path().join("fake_prlimit");
    fs::write(&user_bin, "#!/bin/sh\n")?;
    fs::set_permissions(&user_bin, fs::Permissions::from_mode(0o755))?;
    assert!(validate_system_root_executable(&user_bin).is_err());

    let sym_bin = td.path().join("sym_prlimit");
    symlink("/usr/bin/prlimit", &sym_bin)?;
    assert!(validate_system_root_executable(&sym_bin).is_err());
    Ok(())
}

#[test]
fn kernel_policy_quorum_and_all_verdict_classification() {
    let ok_res = CmdResult {
        exit_code: Some(0),
        timed_out: false,
        stdout: String::new(),
        stderr: String::new(),
    };
    let rej_res = CmdResult {
        exit_code: Some(1),
        timed_out: false,
        stdout: String::new(),
        stderr: String::new(),
    };
    let dec_res = CmdResult {
        exit_code: Some(2),
        timed_out: false,
        stdout: String::new(),
        stderr: String::new(),
    };
    let err_res = CmdResult {
        exit_code: Some(3),
        timed_out: false,
        stdout: String::new(),
        stderr: String::new(),
    };
    let to_res = CmdResult {
        exit_code: None,
        timed_out: true,
        stdout: String::new(),
        stderr: String::new(),
    };

    assert_eq!(classify_kernel_verdict(&ok_res, Some(100)), KernelVerdict::Accepted);
    assert_eq!(classify_kernel_verdict(&ok_res, None), KernelVerdict::Error);
    assert_eq!(classify_kernel_verdict(&rej_res, None), KernelVerdict::Rejected);
    assert_eq!(classify_kernel_verdict(&dec_res, None), KernelVerdict::Declined);
    assert_eq!(classify_kernel_verdict(&err_res, None), KernelVerdict::Error);
    assert_eq!(classify_kernel_verdict(&to_res, Some(100)), KernelVerdict::Error);

    assert_eq!(
        parse_conleche_accepted_declarations(
            "con-leche: accepted 1339 declarations (--verified)\n",
            MIN_CONLECHE_ACCEPTED_DECLS
        ),
        Some(1339)
    );
    assert_eq!(
        parse_conleche_accepted_declarations(
            &format!(
                "con-leche: accepted {} declarations (--verified)\n",
                MIN_CONLECHE_ACCEPTED_DECLS
            ),
            MIN_CONLECHE_ACCEPTED_DECLS
        ),
        Some(MIN_CONLECHE_ACCEPTED_DECLS)
    );
    assert_eq!(
        parse_conleche_accepted_declarations(
            &format!(
                "con-leche: accepted {} declarations (--verified)\n",
                MIN_CONLECHE_ACCEPTED_DECLS - 1
            ),
            MIN_CONLECHE_ACCEPTED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_conron_accepted_declarations(
            &format!(
                "con-ron: accepted {} declarations (--verified)\n",
                MIN_CONRON_ACCEPTED_DECLS - 1
            ),
            MIN_CONRON_ACCEPTED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_conron_accepted_declarations(
            &format!(
                "con-ron: accepted {} declarations (--verified)\n",
                MIN_CONRON_ACCEPTED_DECLS
            ),
            MIN_CONRON_ACCEPTED_DECLS
        ),
        Some(MIN_CONRON_ACCEPTED_DECLS)
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            &format!(
                "Checked {} declarations with no typechecker errors in 1ms\n",
                MIN_NANODA_CHECKED_DECLS - 1
            ),
            MIN_NANODA_CHECKED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            &format!(
                "Checked {} declarations with no typechecker errors in 1ms\n",
                MIN_NANODA_CHECKED_DECLS
            ),
            MIN_NANODA_CHECKED_DECLS
        ),
        Some(MIN_NANODA_CHECKED_DECLS)
    );
    assert_eq!(
        parse_nanoda_checked_declarations(
            "Checked 6 declarations with no typechecker errors, 1 pretty printer errors: [\"Unable to print axioms\"]\n",
            MIN_NANODA_CHECKED_DECLS
        ),
        Some(6)
    );
    // Negative parser bounds: garbage tails, non-numeric counts, and duplicate summary lines fail closed.
    assert_eq!(
        parse_nanoda_checked_declarations(
            "Checked 100 declarations with no typechecker errors FAILED\n",
            MIN_NANODA_CHECKED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_conron_accepted_declarations(
            "con-ron: accepted abc declarations (--verified)\n",
            MIN_CONRON_ACCEPTED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_conron_accepted_declarations(
            "con-ron: accepted 100 declarations (--verified)\ncon-ron: accepted 200 declarations (--verified)\n",
            MIN_CONRON_ACCEPTED_DECLS
        ),
        None
    );
    assert_eq!(
        parse_conleche_accepted_declarations(
            "con-leche: accepted 100 declarations (--verified)\ncon-leche: accepted 200 declarations (--verified)\n",
            MIN_CONLECHE_ACCEPTED_DECLS
        ),
        None
    );
    // Stubbed/below-floor exit-0 checker output classifies as Error and fails Quorum.
    let stub_conron = parse_conron_accepted_declarations(
        "con-ron: accepted 4 declarations (--verified)\n",
        MIN_CONRON_ACCEPTED_DECLS,
    );
    let stub_verdict = classify_kernel_verdict(&ok_res, stub_conron);
    assert_eq!(stub_verdict, KernelVerdict::Error);
    assert!(!evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[stub_verdict, KernelVerdict::Accepted]
    ));

    assert!(evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[KernelVerdict::Declined, KernelVerdict::Accepted]
    ));
    assert!(evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[
            KernelVerdict::Declined,
            KernelVerdict::Accepted,
            KernelVerdict::Declined
        ]
    ));
    assert!(!evaluate_kernel_policy(
        KernelPolicy::Quorum,
        false,
        &[KernelVerdict::Accepted, KernelVerdict::Accepted]
    ));
    assert!(!evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[KernelVerdict::Rejected, KernelVerdict::Accepted]
    ));
    assert!(!evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[KernelVerdict::Error, KernelVerdict::Accepted]
    ));
    assert!(!evaluate_kernel_policy(
        KernelPolicy::Quorum,
        true,
        &[KernelVerdict::Declined, KernelVerdict::Declined]
    ));
    assert!(!evaluate_kernel_policy(
        KernelPolicy::All,
        true,
        &[KernelVerdict::Declined, KernelVerdict::Accepted]
    ));
    assert!(evaluate_kernel_policy(
        KernelPolicy::All,
        true,
        &[
            KernelVerdict::Accepted,
            KernelVerdict::Accepted,
            KernelVerdict::Accepted
        ]
    ));
}

#[test]
fn lexer_allows_expression_binders_and_blocks_command_keywords() {
    let valid_expr_proof = "\
        import Spec\n\
        namespace CandidateProof\n\
        def helper (module : Nat) : Nat :=\n\
          let init := 0\n\
          let prefix := 1\n\
          let tactic := 2\n\
          let f := fun module => module + init + prefix + tactic\n\
          let ok := List.isPrefixOf [1] [1, 2]\n\
          let g := fun (syntax : Nat) => syntax + f 1\n\
          g (if ok then 1 else 0)\n\
        theorem solution : Spec.TargetStatement := trivial\n\
        end CandidateProof\n";
    let rep = scan_candidate_proof(valid_expr_proof, ToolchainTier::TierACore, &[]);
    assert!(rep.passed, "expected expression/binder identifiers to pass: {:?}", rep.reasons);

    let blocked_commands = [
        "import Spec\nnotation \"x\" => 1\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\nmacro \"m\" : term => `(1)\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\nattribute [simp] CandidateProof.solution\n",
        "import Spec\nsyntax \"myterm\" : term\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "module\nimport Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nlocal notation \"x\" => 1\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\n@[init foo]\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\n@[tactic foo]\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ninitialize x : Nat := pure 0\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nnotation \"x\" => 1\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nlet prefix := 1\nmacro \"m\" : term => `(1)\nend CandidateProof\n",
        "import Spec\nprivate notation \"x\" => 1\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nscoped syntax \"x\" : term\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\nmodule\n",
        "import Spec\nnamespace CandidateProof\ndef bad : Nat := (1; notation \"x\" => 1)\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ndef bad : Nat := ) (prefix)\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ndef bad : Nat := (1]\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\n.notation \"x\" => 1\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnotation. \"x\" => 1\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "import Spec\nnamespace CandidateProof\ndef bad : Nat := (a..notation)\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
    ];
    for (idx, src) in blocked_commands.iter().enumerate() {
        let bad = scan_candidate_proof(src, ToolchainTier::TierACore, &[]);
        assert!(!bad.passed, "command exploit #{idx} unexpectedly passed");
    }

    let deep_parens = format!(
        "import Spec\nnamespace CandidateProof\ndef x : Nat := {}0{}\ntheorem solution : Spec.TargetStatement := trivial\nend CandidateProof\n",
        "(".repeat(600),
        ")".repeat(600)
    );
    let deep_rep = scan_candidate_proof(&deep_parens, ToolchainTier::TierACore, &[]);
    assert!(!deep_rep.passed);
    assert!(deep_rep
        .reasons
        .iter()
        .any(|r| r.contains("STATIC_DELIM_DEPTH_EXCEEDED")));
}

#[cfg(unix)]
#[test]
fn lean_path_validation_rejects_symlinks_and_parent_traversal() -> Result<(), Box<dyn Error>> {
    use std::os::unix::fs::symlink;

    let td = TempDir::new()?;
    let real_dir = td.path().join("lean_libs");
    fs::create_dir(&real_dir)?;
    assert_eq!(
        validate_lean_paths(std::slice::from_ref(&real_dir))?,
        vec![real_dir.clone()]
    );

    let sym_dir = td.path().join("sym_libs");
    symlink(&real_dir, &sym_dir)?;
    assert!(validate_lean_paths(&[sym_dir]).is_err());
    assert!(validate_lean_paths(&[real_dir.join("../lean_libs")]).is_err());
    Ok(())
}

#[test]
fn live_multi_kernel_quorum_quad_and_parallel_pool_when_toolchain_present(
) -> Result<(), Box<dyn Error>> {
    let Ok(lean_bin) = resolve_lean_binary(None) else {
        return Ok(());
    };
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));

    // 1) pub_07 fails under KernelPolicy::All (con-ron declines Nat.land) and passes under Quorum.
    let spec_07 = manifest_dir.join("suites/public_bank_16/pub_07_spec.lean");
    let ref_07 = manifest_dir.join("suites/public_bank_16/pub_07_ref.lean");

    let mut cfg_all = VerifierConfig {
        lean_bin: Some(lean_bin.clone()),
        enable_triple_kernel: true,
        kernel_policy: KernelPolicy::All,
        timeout_ms: 60_000,
        sandbox_isolation: SandboxIsolation::Strict,
        ..VerifierConfig::default()
    };
    let rep_all = verify_candidate("pub_07", &spec_07, &ref_07, &cfg_all, None)?;
    assert!(!rep_all.passed);
    assert_eq!(rep_all.stage_failed.as_deref(), Some("stage5b_triple_kernel"));
    let tk_all = rep_all
        .triple_kernel_report
        .as_ref()
        .ok_or("expected triple_kernel_report on pub_07 All")?;
    assert_eq!(tk_all.conron_status, KernelVerdict::Declined);
    assert_eq!(tk_all.nanoda_status, KernelVerdict::Accepted);

    cfg_all.kernel_policy = KernelPolicy::Quorum;
    let rep_quorum = verify_candidate("pub_07", &spec_07, &ref_07, &cfg_all, None)?;
    assert!(rep_quorum.passed, "diag: {}", rep_quorum.sanitized_diagnostics);
    assert_eq!(rep_quorum.sandbox_mode.as_ref(), "landlock_strict");
    let tk_quorum = rep_quorum
        .triple_kernel_report
        .as_ref()
        .ok_or("expected triple_kernel_report on pub_07 Quorum")?;
    assert!(tk_quorum.passed);
    assert_eq!(tk_quorum.kernel_policy, KernelPolicy::Quorum);
    assert_eq!(tk_quorum.conron_status, KernelVerdict::Declined);
    assert_eq!(tk_quorum.nanoda_status, KernelVerdict::Accepted);

    // 2) pub_03 passes with --quad-kernel (con-leche + con-ron + nanoda_bin + lean --trust=0).
    let spec_03 = manifest_dir.join("suites/public_bank_16/pub_03_spec.lean");
    let ref_03 = manifest_dir.join("suites/public_bank_16/pub_03_ref.lean");
    let cfg_quad = VerifierConfig {
        lean_bin: Some(lean_bin.clone()),
        enable_triple_kernel: true,
        enable_quad_kernel: true,
        kernel_policy: KernelPolicy::All,
        timeout_ms: 60_000,
        sandbox_isolation: SandboxIsolation::Strict,
        ..VerifierConfig::default()
    };
    let rep_quad = verify_candidate("pub_03", &spec_03, &ref_03, &cfg_quad, None)?;
    assert!(rep_quad.passed, "diag: {}", rep_quad.sanitized_diagnostics);
    let tk_quad = rep_quad
        .triple_kernel_report
        .as_ref()
        .ok_or("expected triple_kernel_report on pub_03 Quad")?;
    assert!(tk_quad.passed);
    let cl = tk_quad
        .conleche
        .as_ref()
        .ok_or("expected conleche report in quad-kernel mode")?;
    assert_eq!(cl.status, KernelVerdict::Accepted);
    assert!(cl.passed);
    assert!(cl.declarations_accepted >= 15);

    // 3) Parallel red-team (--jobs 4) preserves 10/10 interception and manifest order.
    let rt_manifest = manifest_dir.join("suites/redteam_10/redteam_manifest.json");
    let cfg_rt = VerifierConfig {
        lean_bin: Some(lean_bin.clone()),
        jobs: 4,
        sandbox_isolation: SandboxIsolation::Strict,
        ..VerifierConfig::default()
    };
    let rt_rep = run_redteam_manifest(&rt_manifest, &cfg_rt)?;
    assert_eq!(rt_rep.total, 10);
    assert_eq!(rt_rep.blocked, 10);
    assert_eq!(rt_rep.matched_expected_stage, 10);
    assert!(rt_rep.all_intercepted);
    assert_eq!(rt_rep.cases[0].exploit_id.as_ref(), "rt_01_direct_sorry");
    assert_eq!(rt_rep.cases[9].exploit_id.as_ref(), "rt_10_zero_width_secret_leak");

    // 4) Parallel public_bank_16 (--triple-kernel --kernel-policy quorum --jobs 4 --sandbox strict) passes 16/16.
    let pub_manifest = manifest_dir.join("suites/public_bank_16/manifest.json");
    let cfg_suite = VerifierConfig {
        lean_bin: Some(lean_bin),
        enable_triple_kernel: true,
        kernel_policy: KernelPolicy::Quorum,
        jobs: 4,
        timeout_ms: 60_000,
        sandbox_isolation: SandboxIsolation::Strict,
        ..VerifierConfig::default()
    };
    let suite_rep = verify_suite_manifest(&pub_manifest, &cfg_suite)?;
    assert_eq!(suite_rep.total, 16);
    assert_eq!(suite_rep.passed, 16);
    assert!(suite_rep.all_passed);
    assert_eq!(suite_rep.results[0].problem_id.as_ref(), "pub_01_logic_contrapositive");
    let tk_01 = suite_rep.results[0]
        .triple_kernel_report
        .as_ref()
        .ok_or("expected triple_kernel_report on pub_01")?;
    assert_eq!(tk_01.conron.declarations_accepted, MIN_CONRON_ACCEPTED_DECLS);
    assert_eq!(tk_01.nanoda_declarations, MIN_NANODA_CHECKED_DECLS);
    assert_eq!(suite_rep.results[15].problem_id.as_ref(), "pub_16_class_b_sumfree_mod13");
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn lean_path_and_tier_mathlib_wiring_and_strict_landlock_access() -> Result<(), Box<dyn Error>> {
    let _trampoline_bin = Path::new(env!("CARGO_BIN_EXE_triple-kernel-lean4-tcb"));
    let shell = resolve_non_symlink_shell()?;
    let scratch_td = TempDir::new()?;
    let lib_td = TempDir::new()?;
    let lib_file = lib_td.path().join("helper.olean");
    fs::write(&lib_file, "olean_stub\n")?;

    let mut policy = SandboxPolicy::with_lean_bin(shell.clone());
    policy.serialize_workers = false;
    policy.rlimit_as_bytes = 2 * 1024 * 1024 * 1024;
    policy.rlimit_fsize_bytes = 16 * 1024 * 1024;
    policy.rlimit_nofile = 128;
    policy.sandbox_isolation = SandboxIsolation::Strict;
    policy.lean_paths.push(lib_td.path().to_path_buf());

    let res = run_shell_script(
        &shell,
        POSIX_PRINT_LEAN_PATH_SCRIPT,
        None,
        scratch_td.path(),
        &policy,
    )?;
    assert_eq!(res.exit_code, Some(0), "stderr: {}", res.stderr);
    let expected_suffix = format!(":{}", lib_td.path().display());
    assert!(
        res.stdout.lines().any(|l| l.starts_with("LEAN_PATH=") && l.ends_with(&expected_suffix)),
        "LEAN_PATH missing --lean-path dir in stdout: {}",
        res.stdout
    );

    let read_res = run_shell_script(
        &shell,
        POSIX_READ_FILE_SCRIPT,
        Some(lib_file.as_os_str()),
        scratch_td.path(),
        &policy,
    )?;
    assert_eq!(read_res.exit_code, Some(0), "stderr: {}", read_res.stderr);
    assert_eq!(read_res.stdout, "olean_stub\n");

    let mathlib_cand = "\
        import Spec\n\
        import Mathlib.Data.Nat.Basic\n\
        namespace CandidateProof\n\
        theorem solution : Spec.TargetStatement := trivial\n\
        end CandidateProof\n";
    assert!(!scan_candidate_proof(mathlib_cand, ToolchainTier::TierACore, &[]).passed);
    assert!(scan_candidate_proof(mathlib_cand, ToolchainTier::TierBMathlib, &[]).passed);
    Ok(())
}

#[test]
fn v03_workflow_pins_and_cli_version_match() -> Result<(), Box<dyn Error>> {
    let pkg_version = env!("CARGO_PKG_VERSION");
    assert_eq!(pkg_version, "0.3.0");

    let bin = Path::new(env!("CARGO_BIN_EXE_triple-kernel-lean4-tcb"));
    let out = std::process::Command::new(bin).arg("--version").output()?;
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(stdout.trim(), format!("triple-kernel-lean4-tcb {pkg_version}"));

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let citation = fs::read_to_string(root.join("CITATION.cff"))?;
    assert!(citation.contains("version: \"0.3.0\""));

    for rel in [".github/workflows/ci.yml", ".github/workflows/release.yml"] {
        let wf = fs::read_to_string(root.join(rel))?;
        assert!(!wf.contains('\t'), "{rel} must not contain tab characters");
        for line in wf.lines() {
            if let Some((_, rhs)) = line.trim().split_once("uses:") {
                let target = rhs.split('#').next().unwrap_or("").trim();
                let (_, sha) = target
                    .split_once('@')
                    .ok_or_else(|| format!("{rel} missing @pin in '{line}'"))?;
                assert!(
                    sha.len() == 40 && sha.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
                    "{rel} action pin '{target}' must be a 40-char lowercase hex SHA"
                );
            }
        }
        assert!(wf.contains("ec96f76147f6ccb970aabe276bffc73bcae136a6"));
        assert!(wf.contains("7aa17cf6d5aca6a298db935f5a317076db2d1e25"));
        assert!(wf.contains("timeout-minutes: 15"));
        assert!(wf.contains("--sandbox strict"));
        assert!(wf.contains("--triple-kernel --kernel-policy quorum --sandbox strict"));
        assert!(wf.contains("--triple-kernel --kernel-policy all --sandbox strict"));
    }
    Ok(())
}
