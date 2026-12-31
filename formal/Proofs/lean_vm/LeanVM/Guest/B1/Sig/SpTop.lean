/-
  LeanVM.Guest.B1.Sig.SpTop

  leanSPHINCS's node rows: a node row hashes the node below and its sibling in its bit's order, and
  nodes up a path climb it.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpp
public import LeanVM.Guest.B1.Sig.SphincsRef

/-!
# Node rows and paths

A node row (`spNode`, the guest's `th_node`) hashes the values of the node below and of its sibling,
the left one by its bit (`spNode_iff`), into the node's word.

A path climbs (`Sphincs.OverPermutation.climb`) when each node is the hash of the node below and the
sibling in the order of the index's bit: for any tree whose node is one step (`climb_of_nodes`), and for
the hypertree's (`climb_kstep`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## A node row -/

/-- The value of a value's word. -/
theorem wordValue_valueWord {v : List UInt8} (hv : v.length = 20) : wordValue (valueWord v) = v :=
  ((eq_valueWord_iff hv).mp rfl).2

/-- A value's word holds its twenty bytes. -/
theorem wordHolds_valueWord {v : List UInt8} (hv : v.length = 20) : WordHolds 20 (valueWord v) :=
  ((eq_valueWord_iff hv).mp rfl).1

/-- A node's children in the order of its bit: the child first at `bit = 0`. -/
def nodeOrder (bit : ℕ) (u v : List UInt8) : List UInt8 := if bit = 0 then u ++ v else v ++ u

theorem length_nodeOrder {bit : ℕ} {u v : List UInt8} (hu : u.length = 20) (hv : v.length = 20) :
    (nodeOrder bit u v).length = 40 := by
  unfold nodeOrder
  split <;> simp [hu, hv]

section Rows

variable {rd : Reader} {ρ : SphName → E} {t a x s o : Tm SphName} {bit : ℕ}

/-- **A node row** holds exactly when its words hold their bytes and it writes the hash of the node below
and the sibling, in its bit's order. -/
theorem spNode_iff {outs : List (Tm SphName)} {cut : ℕ} (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p)
    (ho : outs.length = if cut = 0 then 1 else 2) :
    (spNode t a bit x s outs cut).Sat rd ρ ↔ ThHolds (spC0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      (WordHolds 20 (x.eval ρ) ∧ WordHolds 20 (s.eval ρ)) ∧
      outs.map (Tm.eval ρ) = cutWords cut (kstep (thPre (spC0.eval ρ) (t.eval ρ) (a.eval ρ))
        (nodeOrder bit (wordValue (x.eval ρ)) (wordValue (s.eval ρ)))) := by
  unfold spNode nodeOrder
  split
  · exact thNode_iff hc ho
  · rw [thNode_iff hc ho, and_comm (a := WordHolds 20 (s.eval ρ))]

/-- **A node row that writes one word** writes the node's. -/
theorem spNode_one_iff : (spNode t a bit x s [o] 0).Sat rd ρ ↔ ThHolds (spC0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
    (WordHolds 20 (x.eval ρ) ∧ WordHolds 20 (s.eval ρ)) ∧
    o.eval ρ = valueWord (kstep (thPre (spC0.eval ρ) (t.eval ρ) (a.eval ρ))
      (nodeOrder bit (wordValue (x.eval ρ)) (wordValue (s.eval ρ)))) := by
  rw [spNode_iff (.inl rfl) rfl]
  simp only [cutWords, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]

end Rows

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
