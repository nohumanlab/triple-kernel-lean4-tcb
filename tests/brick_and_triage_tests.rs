use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;

use tempfile::TempDir;
use triple_kernel_lean4_tcb::brick_capsule::{
    compile_brick, compute_capsule_sha256, compute_frozen_span_digest, CompileBrickRequest,
    EvidenceTier, ProofGateMode, SynapseBrickCapsule, BRICK_SCHEMA_ID,
};
use triple_kernel_lean4_tcb::runner::VerifierConfig;
use triple_kernel_lean4_tcb::sandbox::resolve_lean_binary;
use triple_kernel_lean4_tcb::sha256::sha256_hex;
use triple_kernel_lean4_tcb::wip_triage::{
    classify_wip_path, classify_wip_path_with_prefixes, compute_plan_sha256, triage_wip,
    BrickTriagePlan, TriageBucket, TriageWipRequest, TRIAGE_SCHEMA_ID,
};

const VALID_SPEC: &str = "\
namespace Spec
def TargetStatement : Prop := ∀ (P Q : Prop), (P → Q) → (¬ Q → ¬ P)
end Spec
";

const VALID_CAND: &str = "\
import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro P Q hpq hnq hp
  exact hnq (hpq hp)
end CandidateProof
";

const SAMPLE_KERNEL_A: &str = "\
// Hopper SM90 fused epilogue
__global__ void fused_add(const float* a, const float* b, float* out, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) {
        out[i] = a[i] + b[i]; /* sum */
    }
}
";

const SAMPLE_KERNEL_A_REFORMATTED: &str = "\
/* multi-line
   cosmetic header comment */
__global__   void   fused_add(const float* a,const float* b,float* out,int n){
  int i=blockIdx.x*blockDim.x+threadIdx.x; // inline note
  if(i<n){out[i]=a[i]+b[i];}
}
";

const SAMPLE_KERNEL_B_LOGIC_EDIT: &str = "\
__global__ void fused_add(const float* a, const float* b, float* out, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) {
        out[i] = a[i] - b[i];
    }
}
";

fn write_fixture_files(
    dir: &Path,
    spec: &str,
    cand: &str,
    kernel_name: &str,
    kernel: &str,
) -> Result<(std::path::PathBuf, std::path::PathBuf, std::path::PathBuf), Box<dyn Error>> {
    let spec_p = dir.join("Spec.lean");
    let cand_p = dir.join("CandidateProof.lean");
    let kern_p = dir.join(kernel_name);
    fs::write(&spec_p, spec)?;
    fs::write(&cand_p, cand)?;
    fs::write(&kern_p, kernel)?;
    Ok((spec_p, cand_p, kern_p))
}

fn make_brick_req(
    problem_id: &str,
    spec: &Path,
    cand: &Path,
    kern: &Path,
    receipt: Option<&Path>,
    out: &Path,
) -> CompileBrickRequest {
    CompileBrickRequest {
        problem_id: problem_id.into(),
        spec_path: spec.to_path_buf(),
        candidate_path: cand.to_path_buf(),
        kernel_path: kern.to_path_buf(),
        silicon_receipt_path: receipt.map(Path::to_path_buf),
        out_path: out.to_path_buf(),
        verifier_cfg: VerifierConfig::default(),
        structural_only: true,
    }
}

#[test]
fn compile_brick_structural_only_sim_projection_and_frozen_span_invariance(
) -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let (spec_p, cand_p, kern_a) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "kernel_a.cu", SAMPLE_KERNEL_A)?;
    let kern_a_fmt = td.path().join("kernel_a_fmt.cu");
    let kern_b = td.path().join("kernel_b.cu");
    fs::write(&kern_a_fmt, SAMPLE_KERNEL_A_REFORMATTED)?;
    fs::write(&kern_b, SAMPLE_KERNEL_B_LOGIC_EDIT)?;

    let out_a = td.path().join("out/brick_a.v1.json");
    let cap_a = compile_brick(&make_brick_req(
        "brick_add_v1", &spec_p, &cand_p, &kern_a, None, &out_a,
    ))?;
    assert_eq!(cap_a.schema.as_ref(), BRICK_SCHEMA_ID);
    assert!(!cap_a.auto_deploy);
    assert_eq!(cap_a.proof_gate_mode, ProofGateMode::StructuralOnly);
    assert!(!cap_a.triple_kernel_verified);
    assert!(!cap_a.lean_zero_trust_passed);
    assert!(cap_a.static_gate_passed);
    assert_eq!(cap_a.evidence_tier, EvidenceTier::SimProjection);
    assert!(cap_a.silicon_receipt.is_none());
    assert_eq!(cap_a.capsule_sha256, compute_capsule_sha256(&cap_a)?);

    let on_disk: SynapseBrickCapsule = serde_json::from_str(&fs::read_to_string(&out_a)?)?;
    assert_eq!(on_disk, cap_a);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&out_a)?.permissions().mode() & 0o777;
        assert_eq!(mode, 0o644);
    }

    let out_fmt = td.path().join("out/brick_fmt.v1.json");
    let cap_fmt = compile_brick(&make_brick_req(
        "brick_add_v1", &spec_p, &cand_p, &kern_a_fmt, None, &out_fmt,
    ))?;
    assert_ne!(cap_a.digests.kernel_raw_sha256, cap_fmt.digests.kernel_raw_sha256);
    assert_eq!(
        cap_a.digests.kernel_frozen_span_sha256,
        cap_fmt.digests.kernel_frozen_span_sha256
    );
    assert_eq!(
        cap_a.digests.kernel_frozen_token_count,
        cap_fmt.digests.kernel_frozen_token_count
    );

    let out_b = td.path().join("out/brick_b.v1.json");
    let cap_b = compile_brick(&make_brick_req(
        "brick_add_v1", &spec_p, &cand_p, &kern_b, None, &out_b,
    ))?;
    assert_ne!(
        cap_a.digests.kernel_frozen_span_sha256,
        cap_b.digests.kernel_frozen_span_sha256
    );

    let (py_a, _) = compute_frozen_span_digest(
        Path::new("k.triton"),
        b"def k(x): # comment\n    return x + 1\n",
    );
    let (py_b, _) =
        compute_frozen_span_digest(Path::new("k.triton"), b"def k(x):\n return x+1 # other\n");
    assert_eq!(py_a, py_b);

    let (rs_a, _) = compute_frozen_span_digest(
        Path::new("k.rs"),
        b"/* outer /* nested */ */ fn f<'a>(x: &'a str) -> char { 'z' }\n",
    );
    let (rs_b, _) = compute_frozen_span_digest(
        Path::new("k.rs"),
        b"fn f<'a>(x:&'a str)->char{'z'} // tail\n",
    );
    assert_eq!(rs_a, rs_b);
    Ok(())
}

#[test]
fn compile_brick_forbids_structural_with_triple_kernel_and_rejects_sorry(
) -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let (spec_p, cand_p, kern_p) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "k.cu", SAMPLE_KERNEL_A)?;
    let out_p = td.path().join("forbidden.v1.json");

    let mut req = make_brick_req("forbidden_combo", &spec_p, &cand_p, &kern_p, None, &out_p);
    req.verifier_cfg.enable_triple_kernel = true;
    assert!(compile_brick(&req).is_err());
    assert!(!out_p.exists());

    let mut req_quad = make_brick_req("forbidden_quad", &spec_p, &cand_p, &kern_p, None, &out_p);
    req_quad.verifier_cfg.enable_quad_kernel = true;
    assert!(compile_brick(&req_quad).is_err());
    assert!(!out_p.exists());

    let sorry_cand = td.path().join("Sorry.lean");
    fs::write(
        &sorry_cand,
        "import Spec\nnamespace CandidateProof\ntheorem solution : Spec.TargetStatement := sorry\nend CandidateProof\n",
    )?;
    assert!(compile_brick(&make_brick_req(
        "sorry_reject", &spec_p, &sorry_cand, &kern_p, None, &out_p,
    ))
    .is_err());
    assert!(!out_p.exists());
    Ok(())
}

#[test]
fn compile_brick_valid_silicon_receipt_sets_real_silicon_tier() -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let (spec_p, cand_p, kern_p) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "k.cu", SAMPLE_KERNEL_A)?;
    let kernel_sha = sha256_hex(SAMPLE_KERNEL_A.as_bytes());
    let receipt_p = td.path().join("h200_receipt.json");
    let receipt_body = format!(
        "{{\"device_name\":\"H200-SXM\",\"spent_usd\":1.75,\"all_checks_passed\":true,\"artifact_sha256\":\"{}\"}}",
        kernel_sha.to_ascii_uppercase()
    );
    fs::write(&receipt_p, receipt_body)?;

    let out_p = td.path().join("real_silicon.v1.json");
    let cap = compile_brick(&make_brick_req(
        "h200_brick", &spec_p, &cand_p, &kern_p, Some(&receipt_p), &out_p,
    ))?;
    assert_eq!(cap.evidence_tier, EvidenceTier::RealSilicon);
    assert!(!cap.auto_deploy);
    let r = cap
        .silicon_receipt
        .as_ref()
        .ok_or("expected verified silicon receipt")?;
    assert_eq!(r.device_name.as_ref(), "H200-SXM");
    assert_eq!(r.artifact_sha256, kernel_sha);
    assert!(r.all_checks_passed);
    assert!((r.spent_usd - 1.75).abs() < 1e-9);
    assert_eq!(cap.capsule_sha256, compute_capsule_sha256(&cap)?);
    Ok(())
}

#[test]
fn compile_brick_rejects_forged_and_incomplete_silicon_receipts() -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let (spec_p, cand_p, kern_p) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "k.cu", SAMPLE_KERNEL_A)?;
    let kernel_sha = sha256_hex(SAMPLE_KERNEL_A.as_bytes());
    let wrong_sha = "0".repeat(64);

    let bad_receipts = [
        format!("{{\"device_name\":\"H200\",\"spent_usd\":0.5,\"all_checks_passed\":true,\"artifact_sha256\":\"{wrong_sha}\"}}"),
        "{\"device_name\":\"H200\",\"spent_usd\":0.5,\"all_checks_passed\":true,\"artifact_sha256\":\"not-hex\"}".to_owned(),
        format!("{{\"device_name\":\"H200\",\"spent_usd\":0.5,\"all_checks_passed\":false,\"artifact_sha256\":\"{kernel_sha}\"}}"),
        format!("{{\"device_name\":\"H200\",\"spent_usd\":0.5,\"artifact_sha256\":\"{kernel_sha}\"}}"),
        format!("{{\"device_name\":\"H200\",\"spent_usd\":-0.01,\"all_checks_passed\":true,\"artifact_sha256\":\"{kernel_sha}\"}}"),
        format!("{{\"device_name\":\"   \",\"spent_usd\":0.0,\"all_checks_passed\":true,\"artifact_sha256\":\"{kernel_sha}\"}}"),
        format!("{{\"spent_usd\":0.0,\"all_checks_passed\":true,\"artifact_sha256\":\"{kernel_sha}\"}}"),
        "[]".to_owned(),
    ];

    for (idx, body) in bad_receipts.iter().enumerate() {
        let rp = td.path().join(format!("bad_{idx}.json"));
        let out_p = td.path().join(format!("should_not_exist_{idx}.json"));
        fs::write(&rp, body)?;
        let res = compile_brick(&make_brick_req(
            &format!("bad_{idx}"), &spec_p, &cand_p, &kern_p, Some(&rp), &out_p,
        ));
        assert!(res.is_err(), "forged receipt #{idx} unexpectedly passed");
        assert!(!out_p.exists(), "forged receipt #{idx} wrote output file");
    }
    Ok(())
}

#[test]
fn compile_brick_rejects_dlp_markers_and_unsafe_paths() -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let dlp_kernel = "// sk-ant-\u{200B}api03-synthetic\n__global__ void f() {}\n";
    let (spec_p, cand_p, kern_p) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "dlp.cu", dlp_kernel)?;
    let out_p = td.path().join("dlp_out.json");
    assert!(compile_brick(&make_brick_req(
        "dlp_kernel", &spec_p, &cand_p, &kern_p, None, &out_p,
    ))
    .is_err());
    assert!(!out_p.exists());

    let clean_k = td.path().join("clean.cu");
    fs::write(&clean_k, SAMPLE_KERNEL_A)?;
    let custom_spec = td.path().join("CanarySpec.lean");
    fs::write(&custom_spec, format!("-- CANARY_FORBID_TEST\n{VALID_SPEC}"))?;
    let mut custom_req = make_brick_req("custom_dlp", &custom_spec, &cand_p, &clean_k, None, &out_p);
    custom_req
        .verifier_cfg
        .extra_forbidden_markers
        .push("CANARY_FORBID_TEST".into());
    assert!(compile_brick(&custom_req).is_err());

    #[cfg(unix)]
    {
        let link_k = td.path().join("link.cu");
        std::os::unix::fs::symlink(&clean_k, &link_k)?;
        assert!(compile_brick(&make_brick_req(
            "symlink_k", &spec_p, &cand_p, &link_k, None, &out_p,
        ))
        .is_err());
    }
    Ok(())
}

#[test]
fn compile_brick_lean_zero_trust_when_toolchain_present() -> Result<(), Box<dyn Error>> {
    if resolve_lean_binary(None).is_err() {
        return Ok(());
    }
    let td = TempDir::new()?;
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let spec_p = manifest_dir.join("suites/public_bank_16/pub_01_spec.lean");
    let cand_p = manifest_dir.join("suites/public_bank_16/pub_01_ref.lean");
    let kern_p = td.path().join("k.cu");
    fs::write(&kern_p, SAMPLE_KERNEL_A)?;
    let out_p = td.path().join("lean_zt.v1.json");

    let cap = compile_brick(&CompileBrickRequest {
        problem_id: "pub_01_brick".into(),
        spec_path: spec_p,
        candidate_path: cand_p,
        kernel_path: kern_p,
        silicon_receipt_path: None,
        out_path: out_p,
        verifier_cfg: VerifierConfig::default(),
        structural_only: false,
    })?;
    assert_eq!(cap.proof_gate_mode, ProofGateMode::LeanZeroTrust);
    assert!(cap.lean_zero_trust_passed);
    assert!(!cap.triple_kernel_verified);
    assert_eq!(cap.evidence_tier, EvidenceTier::SimProjection);
    Ok(())
}

#[test]
fn triage_wip_classifies_five_buckets_deterministically() -> Result<(), Box<dyn Error>> {
    let cases = [
        ("kernels/gemm.cu", TriageBucket::PromoteBrickCandidate),
        ("kernels/gemm.cuh", TriageBucket::PromoteBrickCandidate),
        ("build/out.ptx", TriageBucket::PromoteBrickCandidate),
        ("build/out.cubin", TriageBucket::PromoteBrickCandidate),
        ("src/gate.rs", TriageBucket::PromoteBrickCandidate),
        ("proofs/spec.lean", TriageBucket::PromoteBrickCandidate),
        ("ops/flash.triton", TriageBucket::PromoteBrickCandidate),
        (".session/evidence/run1/metrics.txt", TriageBucket::SealEvidence0444),
        ("serving/h200_receipt.dat", TriageBucket::SealEvidence0444),
        ("serving/metrics.csv", TriageBucket::SealEvidence0444),
        ("scripts/ci/check.sh", TriageBucket::ReviewCorePatch),
        ("scripts/ci/matrix.yaml", TriageBucket::ReviewCorePatch),
        (".github/workflows/ci.yml", TriageBucket::ReviewCorePatch),
        (".github/CODEOWNERS", TriageBucket::ReviewCorePatch),
        ("core/engine/pipeline.cfg", TriageBucket::UnclassifiedHold),
        ("src/__pycache__/mod.cpython-312.pyc", TriageBucket::PurgeTransientNoise),
        ("serving/v3_bench_driver.log", TriageBucket::PurgeTransientNoise),
        ("serving/sentinel_state.json.bak-20261115", TriageBucket::PurgeTransientNoise),
        ("notes.md~", TriageBucket::PurgeTransientNoise),
        ("serving/.DS_Store", TriageBucket::PurgeTransientNoise),
        ("patch_v1.diff", TriageBucket::UnclassifiedHold),
    ];
    for (path, expected) in cases {
        assert_eq!(classify_wip_path(path), expected, "path={path}");
    }
    let custom_prefixes = vec![Box::<str>::from("core/engine")];
    assert_eq!(
        classify_wip_path_with_prefixes("core/engine/pipeline.cfg", &custom_prefixes),
        TriageBucket::ReviewCorePatch
    );
    assert_eq!(
        classify_wip_path_with_prefixes("core/engine_v2/pipeline.cfg", &custom_prefixes),
        TriageBucket::UnclassifiedHold
    );
    assert_eq!(
        classify_wip_path_with_prefixes("archive/core/engine/pipeline.cfg", &custom_prefixes),
        TriageBucket::UnclassifiedHold
    );

    let td = TempDir::new()?;
    let porcelain_a = td.path().join("porcelain_a.txt");
    let porcelain_b = td.path().join("porcelain_b.txt");
    let lines = [
        " M kernels/fused_moe.cu",
        "?? .session/evidence/run1/report.json",
        "?? \"bench/h200 run.csv\"",
        " M scripts/ci/gate.yaml",
        "?? Cargo.toml",
        "?? core/engine/pipeline.cfg",
        "?? serving/run.log",
        "?? serving/old.py.bak-20261118",
        "R  legacy/old.txt -> src/new_gate.rs",
        "?? patch_v1.diff",
    ];
    fs::write(&porcelain_a, format!("{}\n", lines.join("\n")))?;
    let mut rev_lines = lines.to_vec();
    rev_lines.reverse();
    fs::write(&porcelain_b, format!("{}\n", rev_lines.join("\n")))?;

    let out_a = td.path().join("triage_a.v1.json");
    let out_b = td.path().join("triage_b.v1.json");
    let plan_a = triage_wip(&TriageWipRequest {
        porcelain_path: porcelain_a,
        repo_label: Some("demo-repo".into()),
        out_path: out_a.clone(),
        extra_forbidden_markers: Vec::new(),
        extra_core_prefixes: vec!["core/engine".into()],
    })?;
    let plan_b = triage_wip(&TriageWipRequest {
        porcelain_path: porcelain_b,
        repo_label: Some("demo-repo".into()),
        out_path: out_b,
        extra_forbidden_markers: Vec::new(),
        extra_core_prefixes: vec!["core/engine".into()],
    })?;

    assert_eq!(plan_a.schema.as_ref(), TRIAGE_SCHEMA_ID);
    assert!(!plan_a.auto_deploy);
    assert_eq!(plan_a.total_dirty, 10);
    assert!(plan_a.expand_blocked);
    assert_eq!(plan_a.bucket_counts.promote_brick_candidate, 2);
    assert_eq!(plan_a.bucket_counts.seal_evidence_0444, 2);
    assert_eq!(plan_a.bucket_counts.review_core_patch, 3);
    assert_eq!(plan_a.bucket_counts.purge_transient_noise, 2);
    assert_eq!(plan_a.bucket_counts.unclassified_hold, 1);
    assert_eq!(plan_a.plan_sha256, compute_plan_sha256(&plan_a)?);
    assert_eq!(plan_a.entries, plan_b.entries);
    assert_eq!(plan_a.top_directories, plan_b.top_directories);

    let on_disk: BrickTriagePlan = serde_json::from_str(&fs::read_to_string(&out_a)?)?;
    assert_eq!(on_disk, plan_a);
    Ok(())
}

#[test]
fn triage_wip_clean_file_and_fail_closed_rejects() -> Result<(), Box<dyn Error>> {
    let td = TempDir::new()?;
    let empty_p = td.path().join("clean.txt");
    let out_clean = td.path().join("clean_plan.json");
    fs::write(&empty_p, "")?;
    let plan = triage_wip(&TriageWipRequest {
        porcelain_path: empty_p,
        repo_label: None,
        out_path: out_clean,
        extra_forbidden_markers: Vec::new(),
        extra_core_prefixes: Vec::new(),
    })?;
    assert_eq!(plan.total_dirty, 0);
    assert!(!plan.expand_blocked);
    assert_eq!(plan.repo_label.as_ref(), "unspecified");

    let malformed_p = td.path().join("bad.txt");
    fs::write(&malformed_p, "NOT_PORCELAIN\n")?;
    assert!(triage_wip(&TriageWipRequest {
        porcelain_path: malformed_p,
        repo_label: None,
        out_path: td.path().join("bad_out.json"),
        extra_forbidden_markers: Vec::new(),
        extra_core_prefixes: Vec::new(),
    })
    .is_err());

    let dlp_p = td.path().join("dlp_porcelain.txt");
    fs::write(&dlp_p, "?? secrets/token_ghp_synthetic.txt\n")?;
    assert!(triage_wip(&TriageWipRequest {
        porcelain_path: dlp_p,
        repo_label: None,
        out_path: td.path().join("dlp_out.json"),
        extra_forbidden_markers: Vec::new(),
        extra_core_prefixes: Vec::new(),
    })
    .is_err());
    Ok(())
}

#[test]
fn cli_compile_brick_and_triage_wip_smoke() -> Result<(), Box<dyn Error>> {
    let bin = env!("CARGO_BIN_EXE_triple-kernel-lean4-tcb");
    let td = TempDir::new()?;
    let (spec_p, cand_p, kern_p) =
        write_fixture_files(td.path(), VALID_SPEC, VALID_CAND, "k.cu", SAMPLE_KERNEL_A)?;
    let brick_out = td.path().join("cli_brick.v1.json");

    let brick_cmd = Command::new(bin)
        .args(["compile-brick", "--spec"])
        .arg(&spec_p)
        .arg("--candidate")
        .arg(&cand_p)
        .arg("--kernel")
        .arg(&kern_p)
        .arg("--out")
        .arg(&brick_out)
        .args(["--structural-only", "--json"])
        .output()?;
    assert!(brick_cmd.status.success());
    let cap: SynapseBrickCapsule = serde_json::from_slice(&brick_cmd.stdout)?;
    assert_eq!(cap.evidence_tier, EvidenceTier::SimProjection);
    assert_eq!(cap.proof_gate_mode, ProofGateMode::StructuralOnly);

    let forged_receipt = td.path().join("forged.json");
    let forged_out = td.path().join("forged_brick.v1.json");
    fs::write(
        &forged_receipt,
        format!(
            "{{\"device_name\":\"H200\",\"spent_usd\":1.0,\"all_checks_passed\":true,\"artifact_sha256\":\"{}\"}}",
            "f".repeat(64)
        ),
    )?;
    let forged_cmd = Command::new(bin)
        .args(["compile-brick", "--spec"])
        .arg(&spec_p)
        .arg("--candidate")
        .arg(&cand_p)
        .arg("--kernel")
        .arg(&kern_p)
        .arg("--silicon-receipt")
        .arg(&forged_receipt)
        .arg("--out")
        .arg(&forged_out)
        .arg("--structural-only")
        .output()?;
    assert!(!forged_cmd.status.success());
    assert!(!forged_out.exists());

    let porcelain_p = td.path().join("status.txt");
    let triage_out = td.path().join("cli_triage.v1.json");
    fs::write(
        &porcelain_p,
        " M src/demo.rs\n?? logs/run.log\n M core/engine/cfg.txt\n",
    )?;
    let triage_cmd = Command::new(bin)
        .args(["triage-wip", "--porcelain"])
        .arg(&porcelain_p)
        .args([
            "--repo-label",
            "cli-test",
            "--core-prefix",
            "core/engine",
            "--out",
        ])
        .arg(&triage_out)
        .arg("--json")
        .output()?;
    assert!(triage_cmd.status.success());
    let plan: BrickTriagePlan = serde_json::from_slice(&triage_cmd.stdout)?;
    assert_eq!(plan.total_dirty, 3);
    assert!(plan.expand_blocked);
    assert_eq!(plan.bucket_counts.promote_brick_candidate, 1);
    assert_eq!(plan.bucket_counts.purge_transient_noise, 1);
    assert_eq!(plan.bucket_counts.review_core_patch, 1);
    Ok(())
}
