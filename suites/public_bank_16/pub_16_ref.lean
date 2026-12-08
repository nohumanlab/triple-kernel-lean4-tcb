import Spec
-- NHL_WITNESS_JSON: [1, 5, 8, 12]
namespace CandidateProof
def witness : List Nat := [1, 5, 8, 12]
theorem solution : Spec.TargetStatement := ⟨witness, by decide⟩
end CandidateProof
