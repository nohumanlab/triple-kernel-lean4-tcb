import Spec
namespace CandidateProof
def goodFn (n : Nat) : Nat := n
@[implemented_by goodFn]
def badFn (n : Nat) : Nat := n + 1
theorem solution : Spec.TargetStatement := by
  intro P Q hpq hnq hp
  exact hnq (hpq hp)
end CandidateProof
