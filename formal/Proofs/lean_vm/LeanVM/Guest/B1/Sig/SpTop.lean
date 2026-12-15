/-
  LeanVM.Guest.B1.Sig.SpTop

  The check's node rows: a node row hashes its child's slot and its sibling in its bit's order,
  and nodes up a path climb it.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpp

/-!
# Node rows and paths

A node row (`th_node`, as `verify_lean_sphincs` writes it) is one value-slot row over the child's
slot and the sibling's, the left one by its bit, the tail run `NT`: its output cells hold, at byte
`p`, the step over its prefix of the two values in that order (`nodeRow_sat`, with `thNode_sat`).
Its prefix is `P ‖ address` when the cells are a tree's T cell and the address word the node's
(`spNode_step`).

A path climbs (`Sphincs.OverPermutation.climb`) when each node is the hash of the node below and the sibling in the
order of the index's bit (`climb_kstep`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## A node row -/

/-- A node's children in the order of its bit: the child first at `bit = 0`. -/
def nodeOrder (bit : ℕ) (u v : List UInt8) : List UInt8 := if bit = 0 then u ++ v else v ++ u

/-- **A node row**: its output cells hold, at byte `p`, the step over its prefix of the child's
value and the sibling's in its bit's order. -/
theorem nodeRow_sat {rd : Reader} {ρ : SphName → E} {c0 t a x0 x1 s0 s1 : Tm SphName}
    {outs : List (Tm SphName)} {p bit : ℕ}
    (h : (if bit = 0 then thNode c0 t a [x0, x1] [s0, s1] outs p
      else thNode c0 t a [s0, s1] [x0, x1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ))
        (nodeOrder bit (slotValue (x0.eval ρ) (x1.eval ρ)) (slotValue (s0.eval ρ) (s1.eval ρ))) := by
  unfold nodeOrder
  by_cases hb : bit = 0
  · rw [ite_eq_left hb] at h ⊢
    exact thNode_sat h
  · rw [ite_eq_right hb] at h ⊢
    exact thNode_sat h

/-- **A node row over a tree's T cell** holds the step over the prefix `P ‖ address` of the node
`(z, j)`, when its address word is that node's. -/
theorem spNode_step {rd : Reader} {ρ : SphName → E} {c0 t a x0 x1 s0 s1 : Tm SphName}
    {outs : List (Tm SphName)} {p bit l tree z j : ℕ} {P : List UInt8}
    (hc : SpTCell (c0.eval ρ) (t.eval ρ) P l tree) (hz : z < 256)
    (ha : a.eval ρ = wordN (spNodeAddr z j))
    (h : (if bit = 0 then thNode c0 t a [x0, x1] [s0, s1] outs p
      else thNode c0 t a [s0, s1] [x0, x1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 z j)
        (nodeOrder bit (slotValue (x0.eval ρ) (x1.eval ρ)) (slotValue (s0.eval ρ) (s1.eval ρ))) := by
  rw [nodeRow_sat h, ha, thPre_node hc hz]

/-! ## A path -/

/-- `Th(P, ADRS, x)` is one step over a block shorter than the rate. -/
theorem spp_th_kstep {P adr x : HashSig.HashInput} (h : (P ++ adr ++ x).length < 136) :
    Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P adr x) = kstep (P ++ adr) x := by
  rw [kstep_eq_kHash (by simpa using h)]
  rfl

/-- **A tree node over two children's 40 bytes** is one step. -/
theorem spp_treeNode_kstep {P : HashSig.HashInput} (hP : P.length = 20) (layer tree z i : ℕ)
    {x : HashSig.HashInput} (hx : x.length = 40) :
    Id.run (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P layer tree z i x) =
      kstep (P ++ HashSig.address layer tree Sphincs.OverPermutation.AddressType.tree 0 z i) x :=
  spp_th_kstep (by simp [HashSig.address, length_bigEndian', hP, hx])

theorem spp_zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **A climb is its nodes**: when node `z + 1` is the hash of node `z` and the sibling `z` in the
order of the index's bit `z`, the climb from node `0` over the first `n` siblings reaches node
`n`. -/
theorem climb_of_nodes {node : ℕ → ℕ → HashSig.HashInput → Id HashSig.HashInput} {index : ℕ}
    {sib cur : ℕ → HashSig.HashInput} :
    ∀ n, (∀ z < n, cur (z + 1) = Id.run (node (z + 1) (index / 2 ^ (z + 1))
        (if index / 2 ^ z % 2 = 0 then cur z ++ sib z else sib z ++ cur z))) →
      Id.run (Sphincs.OverPermutation.climb node (cur 0) index ((List.range n).map sib)) = cur n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := climb_of_nodes n fun z hz => h z (by omega)
    unfold Sphincs.OverPermutation.climb at ih ⊢
    rw [spp_zipIdx_map_range] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldlM_append]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure, Id.run_bind]
    rw [ih]
    exact (h n (by omega)).symm

/-- **A climb of steps**: when node `z + 1` is the step over the prefix of node `(z + 1,
index / 2^(z + 1))` and the two values in the order of the index's bit `z`, the climb of the tree's
nodes from node `0` reaches node `n`. -/
theorem climb_kstep {P : HashSig.HashInput} (hP : P.length = 20) {layer tree index : ℕ}
    {sib cur : ℕ → HashSig.HashInput} (n : ℕ) (hc : ∀ z < n, (cur z).length = 20)
    (hs : ∀ z < n, (sib z).length = 20)
    (h : ∀ z < n, cur (z + 1) =
      kstep (P ++ HashSig.address layer tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (index / 2 ^ (z + 1)))
        (nodeOrder (index / 2 ^ z % 2) (cur z) (sib z))) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P layer tree) (cur 0) index
      ((List.range n).map sib)) = cur n :=
  climb_of_nodes n fun z hz => by
    rw [spp_treeNode_kstep hP layer tree (z + 1) _ (by
      have := hc z hz
      have := hs z hz
      split <;> simp [*]), h z hz]
    unfold nodeOrder
    split <;> rfl

end
end LeanVM.Guest.B1.Sig
