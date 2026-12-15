namespace Spec
def isSumFreeMod5 (a b c : Nat) : Bool :=
  (a < b) && (b < c) && (c < 5) &&
  ((a + a) % 5 != a) && ((a + a) % 5 != b) && ((a + a) % 5 != c) &&
  ((b + b) % 5 != a) && ((b + b) % 5 != b) && ((b + b) % 5 != c) &&
  ((c + c) % 5 != a) && ((c + c) % 5 != b) && ((c + c) % 5 != c) &&
  ((a + b) % 5 != a) && ((a + b) % 5 != b) && ((a + b) % 5 != c) &&
  ((a + c) % 5 != a) && ((a + c) % 5 != b) && ((a + c) % 5 != c) &&
  ((b + c) % 5 != a) && ((b + c) % 5 != b) && ((b + c) % 5 != c)

def TargetStatement : Prop :=
  ∃ a b c : Nat, a < 5 ∧ b < 5 ∧ c < 5 ∧ isSumFreeMod5 a b c = true
end Spec
