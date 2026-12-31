/-
  LeanVM.Guest.B1.LeanPcs.CapNode

  `lean_pcs_cap_node`: a cap node is the hash of its two children.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Paths
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Vc
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.KeccakLayout

/-!
# `lean_pcs_cap_node`

`lean_pcs_cap_node(node, kid)` reads a cap node's two children, the six cells at `kid`, and the
node's three cells at `node`, each a node in the odd layout. One `KECCAK` hashes the children, the
right one's lanes moved to the even layout beside the left one's, with SHAKE256's padding after
eighty bytes (`capPairCells`). So its relation is that the node at `node` is the hash of the two at
`kid`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak
open _root_.LeanPcs

@[expose] public section

/-! ## Words whose limbs are lanes -/

/-- A word times `y⁻¹` is in `K` exactly when it is `y` times a word of `K`. -/
theorem isInK_mul_y_inv_iff (c : E) : IsInK (c * y⁻¹) ↔ c.limb 0 = 0 ∧ c.limb 2 = 0 := by
  obtain ⟨a0, a1, a2⟩ := c
  rw [ofLimbs_mul_y_inv, isInK_ofLimbs_iff]
  exact and_comm

theorem word_limb2 (a b : ℕ) : (word a b).limb 2 = 0 := K.ofBits_zero

/-- A node's three cells, with the limbs of the odd layout, and the node read off them. -/
theorem nodeAt_cells {rd : Reader} {p : E} {d : Digest320} (h : NodeAt rd p d) :
    ∃ c0 c1 c2 : E, LoadHolds rd p 0 c0 ∧ LoadHolds rd p 1 c1 ∧ LoadHolds rd p 2 c2 ∧
      c0.limb 0 = 0 ∧ c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ nodeOfCells c0 c1 c2 = d := by
  rw [NodeAt, digestOdd, readsAt_three] at h
  exact ⟨_, _, _, h.1, h.2.1, h.2.2, rfl, rfl, rfl, rfl, nodeOfCells_digestOdd d⟩

/-! ## The function -/

/-- **`lean_pcs_cap_node(node, kid)`**: it returns nothing, the six cells at `kid` are two nodes,
and the node at `node` is their hash. -/
def MeaningLeanPcsCapNode (rd : Reader) : List E → List E → Prop
  | [node, kid], rets => rets = [] ∧ ∃ l r : Digest320, NodeAt rd kid l ∧
      NodeAt rd (kid * gen ^ 3) r ∧ NodeAt rd node (nodeOf l r)
  | _, _ => False

/-- **`lean_pcs_cap_node`'s relation of any depth is its meaning**: it calls nothing. -/
theorem lean_pcs_cap_node_relN (rd : Reader) (d : ℕ) (args rets : List E) :
    coreProgram.relN rd (d + 1) fn_idx% «lean_pcs_cap_node» args rets ↔
      MeaningLeanPcsCapNode rd args rets := by
  rw [relN_succ_iff_fnSem find% «lean_pcs_cap_node»]
  vc
  constructor
  · rintro ⟨node, kid, rfl, k0, hk0, k3, hk3, hi0, hi3, k4, hk4, lo4, hlo4, hhi4, k5,
      hk5, lo5, hlo5,
      hhi5, n0, hn0, n1, hn1, n2, hn2, k1, hk1, k2, hk2, -, t1, t2, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, e0, e1, e2, rfl⟩
    rw [word_y_inv] at hi0 hi3 hhi4 hhi5
    obtain ⟨h00, h02⟩ := (isInK_mul_y_inv_iff k0).mp hi0
    obtain ⟨h30, h32⟩ := (isInK_mul_y_inv_iff k3).mp hi3
    obtain ⟨h42, rfl⟩ := (split_iff k4 lo4).mp ⟨hlo4, hhi4⟩
    obtain ⟨h52, rfl⟩ := (split_iff k5 lo5).mp ⟨hlo5, hhi5⟩
    rw [capCells_eq h00 h02 t1 t2 h30 h32 h42 h52, stateOfCells_capPairCells] at e0 e1 e2
    refine ⟨rfl, nodeOfCells k0 k1 k2, nodeOfCells k3 k4 k5, ?_, ?_, ?_⟩
    · rw [NodeAt, digestOdd_nodeOfCells h00 h02 t1 t2]
      exact readsAt_three.mpr ⟨hk0, hk1, hk2⟩
    · rw [NodeAt, digestOdd_nodeOfCells h30 h32 h42 h52]
      exact readsAt_three.mpr ⟨(loadHolds_mul_gen_pow rd kid 3 0 k3).mpr hk3,
        (loadHolds_mul_gen_pow rd kid 3 1 k4).mpr hk4,
            (loadHolds_mul_gen_pow rd kid 3 2 k5).mpr hk5⟩
    · rw [NodeAt, nodeOf_eq, digestOdd_digest320Of_cells, ← e0, ← e1, ← e2]
      exact readsAt_three.mpr ⟨hn0, hn1, hn2⟩
  · intro hm
    obtain ⟨node, kid, rfl⟩ : ∃ node kid, args = [node, kid] := by
      match args, hm with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨rfl, l, r, hl, hr, hn⟩ := hm
    obtain ⟨k0, k1, k2, hk0, hk1, hk2, h00, h02, t1, t2, rfl⟩ := nodeAt_cells hl
    obtain ⟨k3, k4, k5, hk3, hk4, hk5, h30, h32, h42, h52, rfl⟩ := nodeAt_cells hr
    rw [NodeAt, nodeOf_eq, digestOdd_digest320Of_cells, readsAt_three] at hn
    have hc := capCells_eq h00 h02 t1 t2 h30 h32 h42 h52
    refine ⟨node, kid, rfl, k0, hk0, k3, (loadHolds_mul_gen_pow rd kid 3 0 k3).mp hk3, ?_, ?_, k4,
      (loadHolds_mul_gen_pow rd kid 3 1 k4).mp hk4, ofK (k4.limb 0), ofK_isInK _, ?_, k5,
      (loadHolds_mul_gen_pow rd kid 3 2 k5).mp hk5, ofK (k5.limb 0), ofK_isInK _, ?_, _, hn.1, _,
      hn.2.1, _, hn.2.2, k1, hk1, k2, hk2, h02, t1, t2, ?_, ?_, ?_, word_limb2 _ _, word_limb2 _ _,
      word_limb2 _ _, word_limb2 _ _, word_limb2 _ _, word_limb2 _ _, word_limb2 _ _, word_zero,
      word_zero, word_zero, word_zero, ?_, ?_, ?_, rfl⟩
    · rw [word_y_inv]
      exact (isInK_mul_y_inv_iff k0).mpr ⟨h00, h02⟩
    · rw [word_y_inv]
      exact (isInK_mul_y_inv_iff k3).mpr ⟨h30, h32⟩
    · rw [word_y_inv]
      exact ((split_iff k4 _).mpr ⟨h42, rfl⟩).2
    · rw [word_y_inv]
      exact ((split_iff k5 _).mpr ⟨h52, rfl⟩).2
    · rw [capCell3 h30 h32]
      rfl
    · rw [capCell4 h42]
      rfl
    · rw [capCell5 h52]
      rfl
    · rw [hc, stateOfCells_capPairCells]
    · rw [hc, stateOfCells_capPairCells]
    · rw [hc, stateOfCells_capPairCells]

/-- **`lean_pcs_cap_node`'s relation is its meaning.** -/
theorem lean_pcs_cap_node_holds (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_cap_node» args rets ↔ MeaningLeanPcsCapNode rd args rets := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ d => exact (lean_pcs_cap_node_relN rd d args rets).mp hn
  · exact fun h ↦ ⟨1, (lean_pcs_cap_node_relN rd 0 args rets).mpr h⟩

end
end LeanVM.Guest.B1.LeanPcs
