import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have h0 := h 0 1 0 rfl
  exact absurd h0 (by decide)
end CandidateProof
