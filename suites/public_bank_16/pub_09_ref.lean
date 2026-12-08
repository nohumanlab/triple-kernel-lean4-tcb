import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [Spec.sqSum]
    repeat rw [Nat.mul_add]
    try rw [ih]
    repeat rw [Nat.mul_add]
    repeat rw [Nat.add_mul]
    repeat rw [Nat.mul_one]
    repeat rw [Nat.one_mul]
    repeat rw [← Nat.mul_assoc]
    try rw [Nat.mul_comm k 2]
    try rw [Nat.mul_comm (k * k) 2]
    repeat rw [Nat.mul_assoc]
    omega
end CandidateProof
