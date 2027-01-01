/-
  LeanVM.Guest.B1.Sig.SpTop

  leanSPHINCS's node rows: a node row hashes the node below and its sibling in its bit's order, and
  nodes up a path climb it.
-/

module

public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpRows

/-!
# Node rows and paths

A node row (`spNode`, the guest's `th_node`) hashes the values of the node below and of its sibling,
the left one by its bit (`spNode_iff`), into the node's word.

A path climbs (`Sphincs.OverPermutation.climb`) when each node is the hash of the node below and the
sibling in the order of the index's bit: for any tree whose node is one step (`climb_of_nodes`), and for
the hypertree's (`climb_kstep`). `climbAt` are the nodes of a given climb.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## A node row -/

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

/-- **A tree node**, over at most 40 bytes, is one step. -/
theorem treeNode_kstep {P : HashSig.HashInput} (hP : P.length = 20) (layer tree z i : ℕ)
    {x : HashSig.HashInput} (hx : x.length ≤ 40) :
    Id.run (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P layer tree z i x) =
      kstep (P ++ HashSig.address layer tree Sphincs.OverPermutation.AddressType.tree 0 z i) x :=
  sp_th_kstep (by simp only [List.length_append, length_address, hP]; omega)

/-- **A FORS node or leaf**, over at most 40 bytes, is one step. -/
theorem forsNode_kstep {P : HashSig.HashInput} (hP : P.length = 20) (tree leaf c z i : ℕ)
    {x : HashSig.HashInput} (hx : x.length ≤ 40) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z
        (c * 2 ^ (Sphincs.forsTreeHeight - z) + i)) x :=
  sp_th_kstep (by simp only [List.length_append, length_address, hP]; omega)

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
    rw [zipIdx_map_range] at ih ⊢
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
    rw [treeNode_kstep hP layer tree (z + 1) _ (by
      have := hc z hz
      have := hs z hz
      split <;> simp [*]), h z hz]
    unfold nodeOrder
    split <;> rfl

theorem length_tweakableHash (P adr x : List UInt8) :
    (Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P adr x)).length = 20 :=
  length_kHash _

theorem zip_map_range {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- Node `z` of the climb from `v` at the index `s` over the siblings `sib`. -/
def climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) : ℕ → List UInt8
  | 0 => v
  | z + 1 => Id.run (node (z + 1) (s / 2 ^ (z + 1))
      (if s / 2 ^ z % 2 = 0 then climbAt node v s sib z ++ sib z else sib z ++ climbAt node v s sib z))

/-- **A climb reaches its last node.** -/
theorem climb_climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) (n : ℕ) :
    Id.run (Sphincs.OverPermutation.climb node v s ((List.range n).map sib)) = climbAt node v s sib n :=
  climb_of_nodes (cur := climbAt node v s sib) n fun _ _ => rfl

end
end LeanVM.Guest.B1.Sig
