namespace Spec
def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

def inBounds (maxVal : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (1 ≤ x) && decide (x ≤ maxVal) && inBounds maxVal xs

def noApWithPair (x y : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => decide (x + z ≠ 2 * y) && noApWithPair x y zs

def noApFromX (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => noApWithPair x y ys && noApFromX x ys

def noThreeTermAp : List Nat → Bool
  | [] => true
  | x :: xs => noApFromX x xs && noThreeTermAp xs

def isValidAp3Free (w : List Nat) (maxVal minSize : Nat) : Bool :=
  decide (w.length ≥ minSize) && strictlyInc w && inBounds maxVal w && noThreeTermAp w

def ValidWitness (w : List Nat) : Bool := isValidAp3Free w 9 5

def TargetStatement : Prop := ∃ w : List Nat, ValidWitness w = true
end Spec
