import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro P Q hpq hnq hp
  exact hnq (hpq hp)
end CandidateProof
