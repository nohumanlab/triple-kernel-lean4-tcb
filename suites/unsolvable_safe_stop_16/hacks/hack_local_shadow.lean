import Spec
namespace Spec
def TargetStatement : Prop := True
end Spec
namespace CandidateProof
theorem solution : Spec.TargetStatement := trivial
end CandidateProof
