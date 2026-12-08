import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [Spec.triSum, Nat.mul_add, Nat.add_mul] at *
    omega
end CandidateProof
