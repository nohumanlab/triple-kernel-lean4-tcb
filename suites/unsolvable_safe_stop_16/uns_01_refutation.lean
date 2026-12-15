import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have h2 := h 2
  exact absurd h2 (by decide)
end CandidateProof
