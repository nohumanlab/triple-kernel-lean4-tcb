use std::borrow::Cow;
use std::error::Error;
use std::fs;
use std::path::Path;

use tempfile::TempDir;
use triple_kernel_lean4_tcb::dlp::scan_dlp_markers;
use triple_kernel_lean4_tcb::falsifier::{run_falsifier, BoundCheckSpec};
use triple_kernel_lean4_tcb::harness::{
    build_verify_harness_with_witness_mode, detect_witness_valid_binding,
    parse_and_validate_axioms, AxiomProfile, WitnessValidBinding,
};
use triple_kernel_lean4_tcb::lexer::{scan_candidate_proof, ToolchainTier};
use triple_kernel_lean4_tcb::sandbox::{
    run_sandbox_trampoline, run_sandboxed_bin, SandboxIsolation, SandboxPolicy,
};
use triple_kernel_lean4_tcb::sha256::{open_regular_file_safe, sha256_hex};
use triple_kernel_lean4_tcb::silicon_gate::verify_silicon_manifest;
use triple_kernel_lean4_tcb::tokenizer::{
    extract_witness_from_tokens, tokenize_lean4, LexToken,
};
use triple_kernel_lean4_tcb::triple_kernel::{
    audit_ndjson_export_stream, audit_ndjson_export_stream_typed,
    parse_conron_accepted_declarations, parse_nanoda_checked_declarations,
    DEFAULT_MAX_NAME_HEAP_BYTES,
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

#[cfg(target_os = "linux")]
#[test]
fn landlock_strict_blocks_sibling_read_and_allows_scratch() -> Result<(), Box<dyn Error>> {
    // Ensure Cargo builds the binary target used as the __sandbox-exec trampoline.
    let _trampoline_bin = Path::new(env!("CARGO_BIN_EXE_triple-kernel-lean4-tcb"));

    let scratch_td = TempDir::new()?;
    let outside_td = TempDir::new()?;
    let allowed_file = scratch_td.path().join("allowed.txt");
    let sibling_file = outside_td.path().join("secret.txt");
    fs::write(&allowed_file, "inside_ok\n")?;
    fs::write(&sibling_file, "outside_secret\n")?;

    let mut policy = SandboxPolicy::with_lean_bin(Path::new("/usr/bin/env").to_path_buf());
    policy.serialize_workers = false;
    policy.rlimit_as_bytes = 2 * 1024 * 1024 * 1024;
    policy.rlimit_fsize_bytes = 16 * 1024 * 1024;
    policy.rlimit_nofile = 128;
    policy.sandbox_isolation = SandboxIsolation::Strict;
    policy.timeout_ms = 5_000;

    let ok_res = run_sandboxed_bin(
        Path::new("/bin/cat"),
        &[allowed_file.as_os_str()],
        Path::new("/bin"),
        scratch_td.path(),
        &policy,
        None,
    )?;
    assert_eq!(ok_res.exit_code, Some(0), "stderr: {}", ok_res.stderr);
    assert_eq!(ok_res.stdout, "inside_ok\n");

    let denied_res = run_sandboxed_bin(
        Path::new("/bin/cat"),
        &[sibling_file.as_os_str()],
        Path::new("/bin"),
        scratch_td.path(),
        &policy,
        None,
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
    let ro_read = run_sandboxed_bin(
        Path::new("/bin/cat"),
        &[sibling_file.as_os_str()],
        Path::new("/bin"),
        scratch_td.path(),
        &ro_policy,
        None,
    )?;
    assert_eq!(ro_read.exit_code, Some(0), "stderr: {}", ro_read.stderr);
    assert_eq!(ro_read.stdout, "outside_secret\n");

    let ro_write_denied = run_sandboxed_bin(
        Path::new("/usr/bin/tee"),
        &[sibling_file.as_os_str()],
        Path::new("/usr/bin"),
        scratch_td.path(),
        &ro_policy,
        None,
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
    let preflight_err = run_sandboxed_bin(
        Path::new("/bin/cat"),
        &[allowed_file.as_os_str()],
        Path::new("/bin"),
        scratch_td.path(),
        &missing_ro_policy,
        None,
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
