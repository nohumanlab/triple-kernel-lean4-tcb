namespace Spec
def myAppend : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

def TargetStatement : Prop :=
  ∀ (xs ys : List Nat), (myAppend xs ys).length = xs.length + ys.length
end Spec
