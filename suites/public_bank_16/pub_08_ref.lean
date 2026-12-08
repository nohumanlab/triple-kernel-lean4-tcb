import Spec
-- NHL_WITNESS_JSON: [2, 5, 8]
namespace CandidateProof
def witness : List Nat := [2, 5, 8]
theorem solution : Spec.TargetStatement := ⟨witness, by decide⟩
end CandidateProof
