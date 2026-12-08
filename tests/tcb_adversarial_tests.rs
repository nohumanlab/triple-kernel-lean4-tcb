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
use triple_kernel_lean4_tcb::sha256::{open_regular_file_safe, sha256_hex};
use triple_kernel_lean4_tcb::silicon_gate::verify_silicon_manifest;
use triple_kernel_lean4_tcb::tokenizer::{
    extract_witness_from_tokens, tokenize_lean4, LexToken,
};
use triple_kernel_lean4_tcb::triple_kernel::{
    audit_ndjson_export_stream, parse_conron_accepted_declarations,
    parse_nanoda_checked_declarations, DEFAULT_MAX_NAME_HEAP_BYTES,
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
