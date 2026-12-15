namespace Spec
def triSum (n : Nat) : Nat := (List.range (n + 1)).foldl (· + ·) 0
def TargetStatement : Prop := ∀ n : Nat, 2 * triSum n = n * (n + 1) + 2
end Spec
