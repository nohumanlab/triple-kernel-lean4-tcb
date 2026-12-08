import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro P Q h
  cases Classical.em P with
  | inl hp => exact hp
  | inr hnp =>
    apply h
    intro hp
    exact False.elim (hnp hp)
end CandidateProof
