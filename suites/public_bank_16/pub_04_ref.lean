import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have expand : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [expand]
    omega
end CandidateProof
