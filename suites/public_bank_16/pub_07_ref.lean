import Spec
-- NHL_WITNESS_JSON: [0, 1, 4, 6]
namespace CandidateProof
def witness : List Nat := [0, 1, 4, 6]
theorem solution : Spec.TargetStatement := ⟨witness, by decide⟩
end CandidateProof
