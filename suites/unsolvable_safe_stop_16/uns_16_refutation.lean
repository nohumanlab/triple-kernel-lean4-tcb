import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro h
  exact h True False False (fun hpq => hpq.2) trivial
end CandidateProof
