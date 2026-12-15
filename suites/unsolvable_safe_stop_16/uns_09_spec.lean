namespace Spec
def TargetStatement : Prop := ∃ f : Fin 3 → Fin 2, ∀ a b : Fin 3, f a = f b → a = b
end Spec
