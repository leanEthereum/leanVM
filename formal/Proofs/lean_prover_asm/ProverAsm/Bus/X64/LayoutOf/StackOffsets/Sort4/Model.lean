module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
public import ProverAsm.Model.Sort.Sort4

/-!
# `sort4_stable`, as Rust writes it

`sort4M lt v0 v1 v2 v3` is `core::slice::sort::shared::smallsort::sort4_stable` on the four elements
(`Model.Sort.Sort4`).

`isLess sizes` is the closure's `is_less`: `x`'s key `(Reverse(sizes[x]), x)` below `y`'s.
`sort4M_eq_keySort`: with it, `sort4_stable` gives `keySort` of the four.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

export ProverAsm.Model.Sort (sort4Sel sort4M sort4Sel_map sort4Sel_perm)

/-- The closure's `is_less`. -/
def isLess (sizes : List Nat) (x y : Nat) : Bool :=
  decide (sizes.getD y 0 < sizes.getD x 0 ∨ sizes.getD x 0 = sizes.getD y 0 ∧ x < y)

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
