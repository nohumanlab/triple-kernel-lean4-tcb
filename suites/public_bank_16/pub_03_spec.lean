namespace Spec
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triSum n

def TargetStatement : Prop := ∀ n : Nat, 2 * triSum n = n * (n + 1)
end Spec
