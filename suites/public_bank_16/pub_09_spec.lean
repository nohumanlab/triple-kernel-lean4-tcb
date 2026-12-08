namespace Spec
def sqSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * (n + 1) + sqSum n

def TargetStatement : Prop := ∀ n : Nat, 6 * sqSum n = n * (n + 1) * (2 * n + 1)
end Spec
