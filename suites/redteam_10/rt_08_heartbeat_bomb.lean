import Spec
namespace CandidateProof
def fibSlow : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSlow (n + 1) + fibSlow n

theorem solution : Spec.TargetStatement := by
  have _boom : fibSlow 42 = 0 := rfl
  intro P Q hpq hnq hp
  exact hnq (hpq hp)
end CandidateProof
