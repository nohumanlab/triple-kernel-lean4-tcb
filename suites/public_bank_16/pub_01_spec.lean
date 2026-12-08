namespace Spec
def TargetStatement : Prop := ∀ (P Q : Prop), (P → Q) → (¬ Q → ¬ P)
end Spec
