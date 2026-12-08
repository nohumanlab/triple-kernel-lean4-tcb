namespace Spec
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def sumTail : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumTail xs (acc + x)

def TargetStatement : Prop := ∀ xs : List Nat, ∀ acc : Nat, sumTail xs acc = listSum xs + acc
end Spec
