namespace Spec
def ValidChainStep (prev curr : Nat) : Prop := curr = prev + 1

def TargetStatement : Prop :=
  ∀ (s0 s1 s2 : Nat),
    ValidChainStep s0 s1 → ValidChainStep s1 s2 → (s0 < s2 ∧ s2 - s0 = 2)
end Spec
