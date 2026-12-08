import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [Spec.powSum]
    rw [Nat.pow_succ]
    omega
end CandidateProof
