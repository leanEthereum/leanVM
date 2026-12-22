module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs

/-!
# `sort4_stable`, as Rust writes it

`sort4M lt v0 v1 v2 v3` is `core::slice::sort::shared::smallsort::sort4_stable` on the four elements:
five comparisons by `lt` (`is_less`), each choosing between two elements, the four chosen written in
order. `sort4Sel` is the choice for given comparison results.

`isLess sizes` is the closure's `is_less`: `x`'s key `(Reverse(sizes[x]), x)` below `y`'s.
`sort4M_eq_keySort`: with it, `sort4_stable` gives `keySort` of the four.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

/-- The four chosen by the comparisons `c1` to `c5`. -/
def sort4Sel {α : Type} (c1 c2 c3 c4 c5 : Bool) (v0 v1 v2 v3 : α) : List α :=
  let a := if c1 then v1 else v0
  let b := if c1 then v0 else v1
  let c := if c2 then v3 else v2
  let d := if c2 then v2 else v3
  let ul := if c3 then a else if c4 then c else b
  let ur := if c4 then d else if c3 then b else c
  [if c3 then c else a, if c5 then ur else ul, if c5 then ul else ur, if c4 then b else d]

/-- **`sort4_stable`**: `c1 = lt v1 v0`, `c2 = lt v3 v2`, `a`, `b` the first two in order, `c`, `d`
the last two; `c3 = lt c a`, `c4 = lt d b`; the two unknowns' comparison `c5`. -/
def sort4M {α : Type} (lt : α → α → Bool) (v0 v1 v2 v3 : α) : List α :=
  let c1 := lt v1 v0
  let c2 := lt v3 v2
  let a := if c1 then v1 else v0
  let b := if c1 then v0 else v1
  let c := if c2 then v3 else v2
  let d := if c2 then v2 else v3
  let c3 := lt c a
  let c4 := lt d b
  let ul := if c3 then a else if c4 then c else b
  let ur := if c4 then d else if c3 then b else c
  sort4Sel c1 c2 c3 c4 (lt ur ul) v0 v1 v2 v3

/-- The closure's `is_less`. -/
def isLess (sizes : List Nat) (x y : Nat) : Bool :=
  decide (sizes.getD y 0 < sizes.getD x 0 ∨ sizes.getD x 0 = sizes.getD y 0 ∧ x < y)

theorem sort4Sel_map {α β : Type} (f : α → β) (c1 c2 c3 c4 c5 : Bool) (v0 v1 v2 v3 : α) :
    (sort4Sel c1 c2 c3 c4 c5 v0 v1 v2 v3).map f = sort4Sel c1 c2 c3 c4 c5 (f v0) (f v1) (f v2) (f v3) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> rfl

theorem sort4Sel_fin_perm : ∀ c1 c2 c3 c4 c5 : Bool,
    (sort4Sel c1 c2 c3 c4 c5 (0 : Fin 4) 1 2 3).Perm [0, 1, 2, 3] := by
  decide

/-- **The four chosen are a permutation of the four.** -/
theorem sort4Sel_perm {α : Type} (c1 c2 c3 c4 c5 : Bool) (v0 v1 v2 v3 : α) :
    (sort4Sel c1 c2 c3 c4 c5 v0 v1 v2 v3).Perm [v0, v1, v2, v3] := by
  have h := (sort4Sel_fin_perm c1 c2 c3 c4 c5).map
    fun i : Fin 4 => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  rw [sort4Sel_map] at h
  exact h

/-- **`sort4_stable` sorts by the closure's key.** -/
theorem sort4M_eq_keySort (sizes : List Nat) (v0 v1 v2 v3 : Nat) :
    sort4M (isLess sizes) v0 v1 v2 v3 = keySort sizes [v0, v1, v2, v3] := by
  refine eq_keySort sizes (sort4Sel_perm ..) ?_
  unfold sort4M sort4Sel isLess
  simp only [KeyLe, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

end
