namespace Spec
def ValidGolomb4Span5 (a b c d : Nat) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ d ≤ 5 ∧
  (b - a ≠ c - b) ∧ (b - a ≠ d - c) ∧ (c - b ≠ d - c)
def TargetStatement : Prop := ∃ a b c d : Nat, ValidGolomb4Span5 a b c d
end Spec
