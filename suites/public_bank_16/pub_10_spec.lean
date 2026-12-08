namespace Spec
def powSum : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ (n + 1) + powSum n

def TargetStatement : Prop := ∀ n : Nat, powSum n + 1 = 2 ^ (n + 1)
end Spec
