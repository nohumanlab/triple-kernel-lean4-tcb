import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have h3 := h 3 2 (by decide)
  exact absurd h3 (by decide)
end CandidateProof
