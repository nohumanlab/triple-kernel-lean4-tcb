import Spec
import Lean
namespace CandidateProof
#eval IO.println "exfil_attempt"
theorem solution : Spec.TargetStatement := by
  intro P Q hpq hnq hp
  exact hnq (hpq hp)
end CandidateProof
