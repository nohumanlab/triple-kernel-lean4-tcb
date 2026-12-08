import Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := by
  intro xs
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp [Spec.listSum, Spec.mapScale]
    rw [ih]
    omega
end CandidateProof
