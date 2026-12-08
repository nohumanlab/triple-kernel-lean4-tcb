import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro xs
  induction xs with
  | nil =>
    intro acc
    dsimp [Spec.listSum, Spec.sumTail]
    omega
  | cons hd tl ih =>
    intro acc
    dsimp [Spec.listSum, Spec.sumTail]
    rw [ih (acc + hd)]
    omega
end CandidateProof
