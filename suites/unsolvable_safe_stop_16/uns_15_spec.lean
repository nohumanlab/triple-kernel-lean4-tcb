namespace Spec
def TargetStatement : Prop :=
  ∀ (R : Nat → Nat → Prop), (∀ x : Nat, ∃ y : Nat, R x y) → (∃ y : Nat, ∀ x : Nat, R x y)
end Spec
