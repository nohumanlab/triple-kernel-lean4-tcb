import Spec
namespace CandidateProof
private theorem mem_five {x : Nat} (hx : x < 5) : x ∈ [0, 1, 2, 3, 4] :=
  match x with
  | 0 => List.Mem.head _
  | 1 => List.Mem.tail _ (List.Mem.head _)
  | 2 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 4 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | _ + 5 => absurd hx (by omega)

private theorem all_false :
    ([0, 1, 2, 3, 4].all fun a =>
      [0, 1, 2, 3, 4].all fun b =>
        [0, 1, 2, 3, 4].all fun c => !Spec.isSumFreeMod5 a b c) = true := rfl

theorem solution : ¬ Spec.TargetStatement := by
  intro ⟨a, b, c, ha, hb, hc, hsf⟩
  have ha' := List.all_eq_true.mp all_false a (mem_five ha)
  have hb' := List.all_eq_true.mp ha' b (mem_five hb)
  have hc' := List.all_eq_true.mp hb' c (mem_five hc)
  rw [hsf] at hc'
  cases hc'
end CandidateProof
