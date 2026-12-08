import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro xs ys
  induction xs with
  | nil => simp [Spec.myAppend]
  | cons x tail ih =>
    simp [Spec.myAppend, ih]
    omega
end CandidateProof
