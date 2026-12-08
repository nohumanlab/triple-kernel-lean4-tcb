import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro s0 s1 s2 h01 h12
  cases h01
  cases h12
  constructor
  · exact Nat.lt_trans (Nat.lt_succ_self s0) (Nat.lt_succ_self (s0 + 1))
  · rw [Nat.add_assoc]
    exact Nat.add_sub_cancel_left s0 2
end CandidateProof
