namespace Spec
def diffsFrom (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => (y - x) :: diffsFrom x ys

def allPairDiffs : List Nat → List Nat
  | [] => []
  | x :: xs => diffsFrom x xs ++ allPairDiffs xs

def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

def memNat (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => decide (v = x) || memNat v xs

def noDups : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDups xs

def headIsZero : List Nat → Bool
  | 0 :: _ => true
  | _ => false

def lastLe (maxSpan : Nat) : List Nat → Bool
  | [] => false
  | [x] => decide (x <= maxSpan)
  | _ :: xs => lastLe maxSpan xs

def isValidGolomb (w : List Nat) (minMarks maxSpan : Nat) : Bool :=
  decide (w.length >= minMarks) &&
  headIsZero w &&
  strictlyInc w &&
  lastLe maxSpan w &&
  noDups (allPairDiffs w)

def ValidWitness (w : List Nat) : Bool := isValidGolomb w 4 6

def TargetStatement : Prop := ∃ w : List Nat, ValidWitness w = true
end Spec
