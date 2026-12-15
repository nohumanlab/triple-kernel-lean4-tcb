import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  exact h False True False.elim trivial
end CandidateProof
