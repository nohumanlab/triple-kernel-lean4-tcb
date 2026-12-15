import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have hd := h 0 1 2 rfl rfl
  exact absurd hd (by decide)
end CandidateProof
