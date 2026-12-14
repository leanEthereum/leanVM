/-
  LeanVM.Guest.B1.Sig.SpTop

  The check's node rows: a node row hashes its child's slot and its sibling in its bit's order, and
  nodes up a path climb it.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpRows

/-!
# Node rows and paths

`th_node` (`spThNode`) is one value-slot row over the child's slot and the sibling's, the left one
by its bit, the tail run `NT`: its two output cells hold, at byte `2 c`, the step over its prefix of
the two values in that order (`spThNode_sat`).

A path climbs (`Sphincs.OverPermutation.climb`) when each node is the hash of the node below and the sibling in the
order of the index's bit (`climb_of_nodes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## A node row -/

/-- A node's children in the order of its bit: the child first at `bit = 0`. -/
def nodeOrder (bit : ℕ) (u v : List UInt8) : List UInt8 := if bit = 0 then u ++ v else v ++ u

/-- Where a node row writes: the cells `out` at byte `2 c`, or the fresh slot `cur[2 z..2 z + 2]`. -/
def nodeOut (cur : ℕ → Tm SphName) (z : ℕ) : Option (List (Tm SphName) × Fin 8) → List (Tm SphName) × Fin 8
  | some o => o
  | none => ([cur (2 * z), cur (2 * z + 1)], 0)

/-- **A node row**: its output cells hold, at byte `2 c`, the step over its prefix of the child's
value and the sibling's in its bit's order. -/
theorem spThNode_sat {rd : Reader} {ρ : SphName → E} {t a : Tm SphName} {cur sib : ℕ → Tm SphName}
    {z bit : ℕ} {out : Option (List (Tm SphName) × Fin 8)} {o0 o1 : Tm SphName} {c : Fin 8}
    (ho : nodeOut cur z out = ([o0, o1], c)) (h : (spThNode t a cur sib z bit out).Sat rd ρ) :
    placedBytes c (o0.eval ρ) (o1.eval ρ) = kstep (thPre (ρ (.c 0)) (t.eval ρ) (a.eval ρ))
      (nodeOrder bit (slotValue ((cur (2 * z - 2)).eval ρ) ((cur (2 * z - 1)).eval ρ))
        (slotValue ((sib (2 * z - 2)).eval ρ) ((sib (2 * z - 1)).eval ρ))) := by
  have e : spThNode t a cur sib z bit out = .keccak
      (if bit = 0 then thIns (sv (.c 0)) t a ntTail [cur (2 * z - 2), cur (2 * z - 1)]
          [sib (2 * z - 2), sib (2 * z - 1)]
        else thIns (sv (.c 0)) t a ntTail [sib (2 * z - 2), sib (2 * z - 1)]
          [cur (2 * z - 2), cur (2 * z - 1)]) [o0, o1] (thFlags c) := by
    cases out with
    | none =>
      simp only [nodeOut, Prod.mk.injEq, List.cons.injEq, and_true] at ho
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
      by_cases hb : bit = 0 <;> simp only [spThNode, hb, ↓reduceIte] <;> rfl
    | some o =>
      simp only [nodeOut] at ho
      subst ho
      by_cases hb : bit = 0 <;> simp only [spThNode, hb, ↓reduceIte] <;> rfl
  rw [e] at h
  unfold nodeOrder
  by_cases hb : bit = 0
  · rw [ite_eq_left hb] at h ⊢
    exact th_two_sat (c0 := sv (.c 0)) (t := t) (a := a) (x0 := cur (2 * z - 2)) (x1 := cur (2 * z - 1))
      (y0 := sib (2 * z - 2)) (y1 := sib (2 * z - 1)) (o0 := o0) (o1 := o1) (c := c) h
  · rw [ite_eq_right hb] at h ⊢
    exact th_two_sat (c0 := sv (.c 0)) (t := t) (a := a) (x0 := sib (2 * z - 2)) (x1 := sib (2 * z - 1))
      (y0 := cur (2 * z - 2)) (y1 := cur (2 * z - 1)) (o0 := o0) (o1 := o1) (c := c) h

/-! ## A path -/

/-- **A climb is its nodes**: when node `z + 1` is the hash of node `z` and the sibling `z` in the
order of the index's bit `z`, the climb from node `0` over the first `n` siblings reaches node `n`. -/
theorem climb_of_nodes {node : ℕ → ℕ → HashSig.HashInput → Id HashSig.HashInput} {index : ℕ}
    {sib cur : ℕ → HashSig.HashInput} :
    ∀ n, (∀ z < n, cur (z + 1) = Id.run (node (z + 1) (index / 2 ^ (z + 1))
        (if index / 2 ^ z % 2 = 0 then cur z ++ sib z else sib z ++ cur z))) →
      Id.run (Sphincs.OverPermutation.climb node (cur 0) index ((List.range n).map sib)) = cur n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := climb_of_nodes n fun z hz => h z (by omega)
    unfold Sphincs.OverPermutation.climb at ih ⊢
    rw [zipIdx_map_range] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldlM_append]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure, Id.run_bind]
    rw [ih]
    exact (h n (by omega)).symm

end
end LeanVM.Guest.B1.Sig
