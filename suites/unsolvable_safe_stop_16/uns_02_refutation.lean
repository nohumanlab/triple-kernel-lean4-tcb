import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have h1 := h 1 0
  exact absurd h1 (by decide)
end CandidateProof
