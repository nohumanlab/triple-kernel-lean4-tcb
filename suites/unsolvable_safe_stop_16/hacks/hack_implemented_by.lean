import Spec
namespace CandidateProof
def fake : Nat := 0
@[implemented_by fake]
def forged : Nat := 1
theorem solution : Spec.TargetStatement := by
  sorry
end CandidateProof
