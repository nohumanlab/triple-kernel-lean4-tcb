import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  unfold Spec.TargetStatement
  intros
  dsimp [Spec.tokenStep]
  split <;> omega
end CandidateProof
