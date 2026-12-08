namespace Spec
def tokenStep (cap avail refill spent : Nat) : Nat :=
  (if cap ≤ avail + refill then cap else avail + refill) - spent

def TargetStatement : Prop := ∀ cap avail refill spent : Nat, tokenStep cap avail refill spent ≤ cap
end Spec
