import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro ⟨a, b, c, d, hab, hbc, hcd, hd, h1, h2, h3⟩
  omega
end CandidateProof
