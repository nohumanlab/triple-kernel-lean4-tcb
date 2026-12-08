import Spec
-- NHL_WITNESS_JSON: [1, 2, 4, 8, 9]
namespace CandidateProof
def witness : List Nat := [1, 2, 4, 8, 9]
theorem solution : Spec.TargetStatement := ⟨witness, by decide⟩
end CandidateProof
