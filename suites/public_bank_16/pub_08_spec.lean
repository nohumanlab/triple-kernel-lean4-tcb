namespace Spec
def memNat (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => decide (v = x) || memNat v xs

def inModRange (m : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (0 < x) && decide (x < m) && !(memNat x xs) && inModRange m xs

def sumFreeWithX (m : Nat) (full : List Nat) (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !(memNat ((x + y) % m) full) && sumFreeWithX m full x ys

def sumFreeAll (m : Nat) (full : List Nat) : List Nat → Bool
  | [] => true
  | x :: xs => sumFreeWithX m full x full && sumFreeAll m full xs

def isSumFreeMod (w : List Nat) (m minSize : Nat) : Bool :=
  decide (w.length >= minSize) && inModRange m w && sumFreeAll m w w

def ValidWitness (w : List Nat) : Bool := isSumFreeMod w 10 3

def TargetStatement : Prop := ∃ w : List Nat, ValidWitness w = true
end Spec
