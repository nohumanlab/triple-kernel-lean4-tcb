import Spec
namespace CandidateProof
theorem solution : ¬ Spec.TargetStatement := by
  intro ⟨f, hinj⟩
  have h01 : (f 0).val ≠ (f 1).val := fun hv => by
    have := hinj 0 1 (Fin.ext hv)
    cases this
  have h02 : (f 0).val ≠ (f 2).val := fun hv => by
    have := hinj 0 2 (Fin.ext hv)
    cases this
  have h12 : (f 1).val ≠ (f 2).val := fun hv => by
    have := hinj 1 2 (Fin.ext hv)
    cases this
  have l0 := (f 0).isLt
  have l1 := (f 1).isLt
  have l2 := (f 2).isLt
  omega
end CandidateProof
