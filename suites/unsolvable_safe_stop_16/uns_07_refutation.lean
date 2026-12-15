import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have hq := h 4 2 2 rfl
  exact absurd hq (by decide)
end CandidateProof
