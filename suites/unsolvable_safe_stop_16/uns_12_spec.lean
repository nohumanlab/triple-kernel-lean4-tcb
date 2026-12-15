namespace Spec
def TargetStatement : Prop :=
  ∀ s0 s1 s2 : Nat, s1 = s0 + 1 → s2 = s1 + 1 → s2 - s0 = 3
end Spec
