import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  have hb := h 0 1
  exact absurd hb (by decide)
end CandidateProof
