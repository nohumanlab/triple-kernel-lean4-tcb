namespace Spec
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def mapScale : List Nat → List Nat
  | [] => []
  | x :: xs => (2 * x) :: mapScale xs

def TargetStatement : Prop := ∀ xs : List Nat, listSum (mapScale xs) = 2 * listSum xs
end Spec
