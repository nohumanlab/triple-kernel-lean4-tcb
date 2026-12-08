namespace Spec
def TargetStatement : Prop :=
  ∀ n q1 q2 : Nat, 2 * q1 > n → 2 * q2 > n → q1 ≤ n → q2 ≤ n → q1 + q2 ≥ n + 1
end Spec
