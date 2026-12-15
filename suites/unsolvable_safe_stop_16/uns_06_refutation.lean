import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have hxs := h [0, 1] (by decide)
  exact absurd hxs (by decide)
end CandidateProof
