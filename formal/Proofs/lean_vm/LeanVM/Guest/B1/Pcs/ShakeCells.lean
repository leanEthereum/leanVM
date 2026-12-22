/-
  LeanVM.Guest.B1.Pcs.ShakeCells

  A `KECCAK` atom as one node of leanPCS's tree: the cells of the two children, SHAKE256's padding
  as data, and the node's digest in the cells it writes.
-/

module

public import LeanVM.Guest.B1.Pcs.Frames
public import LeanVM.Guest.Pcs.ShakeChain
public import LeanVM.Guest.Value.KeccakChain
import LeanVM.Guest.Value.KeccakEval
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# A node of the tree as one `KECCAK`

A node of leanPCS's Merkle tree is SHAKE256-320 of its children's `80` bytes, one permutation of
`pairBlock` (`shake256_320_pair`). `shake_levels` (`lean_ethereum.py`) lays the block out in the
cells of a `KECCAK` that reads no state, the padding as data:

* a child on the left goes as it lies, in the odd layout (`digestOdd`), before its hinted sibling's
  cells and the padding (`pairOdd`);
* a child on the right follows its sibling's cells in the even layout, its first lane beside the
  sibling's last (`pairEven`).

`sibOf` reads a hinted sibling's digest off its three cells (`digestSib_sibOf`).
`keccak_pairOdd`, `keccak_pairEven`: such a `KECCAK`, writing its state in the odd layout, leaves
the node's digest in its first three cells (`digestOdd`), every cell's top limb zero.
`climbNode_succ`: a path's node one level up.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Value.Keccak
open LeanPcs

/-! ## The padding's cells -/

/-- `PCS_PAD`: SHAKE256's suffix `0x1F` at a cell's first byte. -/
def padLo : E := E.ofLimbs (K.ofLane 0x1F) 0 0

/-- `PCS_PAD_HI`: the suffix at the first byte of a cell's limb `1`. -/
def padHi : E := E.ofLimbs 0 (K.ofLane 0x1F) 0

/-- `CLOSE`: the padding's last byte `0x80` at the last byte of a cell's limb `0`. -/
def closeLo : E := E.ofLimbs (K.ofLane 0x8000000000000000) 0 0

/-- `PCS_CLOSE_HI`: the padding's last byte at a cell's last byte. -/
def closeHi : E := E.ofLimbs 0 (K.ofLane 0x8000000000000000) 0

theorem word_padLo : word 31 0 = padLo := rfl

theorem word_padHi : word 0 31 = padHi := rfl

theorem word_closeLo : word (2 ^ 63) 0 = closeLo := rfl

theorem word_closeHi : word 0 (2 ^ 63) = closeHi := rfl

/-! ## A sibling's cells -/

/-- The digest a hinted sibling's three cells hold: lanes `0, 1` in the first, `4` in the second,
`2, 3` in the third. -/
def sibOf (s0 s1 s2 : E) : Digest320 :=
  #v[(s0.limb 0).lane, (s0.limb 1).lane, (s2.limb 0).lane, (s2.limb 1).lane, (s1.limb 0).lane]

/-- **A hinted sibling's cells are its digest's** (`digestSib`), where the outer cells' top limbs
are zero and the middle one is in `K`. -/
theorem digestSib_sibOf {s0 s1 s2 : E} (h0 : s0.limb 2 = 0) (h1 : IsInK s1)
    (h2 : s2.limb 2 = 0) : digestSib (sibOf s0 s1 s2) = [s0, s1, s2] := by
  have e0 := eq_ofLimbs_of_limb2 h0
  have e2 := eq_ofLimbs_of_limb2 h2
  have e1 : s1 = E.ofLimbs (s1.limb 0) 0 0 := by
    conv_lhs => rw [eq_ofLimbs s1, h1.1, h1.2]
  conv_rhs => rw [e0, e1, e2]
  rfl

/-- A digest's cells in the odd layout have zero top limbs. -/
theorem digestOdd_top (d : Digest320) {j : ℕ} : ((digestOdd d).getD j 0).limb 2 = 0 :=
  limb2_getD (fun c hc ↦ by
    simp only [digestOdd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl) j

/-! ## The block of a node -/

/-- The thirteen cells of a node's block, the node's left child `l` as it lies in the odd layout,
then the right child `r`'s cells as a hinted sibling's, the padding and the zero capacity. -/
def pairOdd (l r : Digest320) : List E :=
  [(digestOdd l).getD 0 0, (digestOdd l).getD 1 0, (digestOdd l).getD 2 0, (digestSib r).getD 0 0,
    (digestSib r).getD 2 0, (digestSib r).getD 1 0 + padHi, 0, 0, closeHi, 0, 0, 0, 0]

/-- The thirteen cells of a node's block in the even layout, the left child `l`'s cells as a
hinted sibling's, the right child `r`'s first lane beside `l`'s last, the padding and the zero
capacity. -/
def pairEven (l r : Digest320) : List E :=
  [(digestSib l).getD 0 0, (digestSib l).getD 2 0, (digestSib l).getD 1 0 + (digestOdd r).getD 0 0,
    (digestOdd r).getD 1 0, (digestOdd r).getD 2 0, padLo, 0, 0, closeLo, 0, 0, 0, 0]

private theorem getElem_stateOfCells (cs : Fin 13 → E) (odd : Bool) (i : ℕ) (hi : i < 25) :
    (stateOfCells cs odd)[i] =
      ((cs ⟨laneCellIdx odd i, laneCellIdx_lt odd hi⟩).limb (Keccak.laneLimb odd i)).lane := by
  rw [← lane_stateOfCells_nat cs odd i hi]
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

private theorem laneLimb_odd (i : ℕ) : Keccak.laneLimb true i = if i % 2 = 0 then 1 else 0 := by
  refine Fin.ext ?_
  simp only [Keccak.laneLimb, Keccak.laneLimbIdx, true_or, ite_true]
  split <;> rename_i h <;> simp <;> omega

private theorem laneLimb_even (i : ℕ) :
    Keccak.laneLimb false i = if i < 17 then (if i % 2 = 0 then 0 else 1)
      else (if i % 2 = 0 then 1 else 0) := by
  refine Fin.ext ?_
  simp only [Keccak.laneLimb, Keccak.laneLimbIdx, Bool.false_eq_true, false_or]
  split_ifs <;> simp <;> omega

/-- **The cells `pairOdd` hold `pairBlock`**, in the odd layout. -/
theorem stateOfCells_pairOdd {I : Fin 13 → E} {l r : Digest320}
    (hI : ∀ c : Fin 13, I c = (pairOdd l r).getD c 0) : stateOfCells I true = pairBlock l r := by
  refine Vector.ext fun i hi ↦ ?_
  rw [getElem_stateOfCells I true i hi, laneLimb_odd]
  interval_cases i <;>
    simp [hI, pairOdd, digestOdd, digestSib, padHi, closeHi, pairBlock, laneCellIdx, limb_add, limb_zero]

/-- **The cells `pairEven` hold `pairBlock`**, in the even layout. -/
theorem stateOfCells_pairEven {I : Fin 13 → E} {l r : Digest320}
    (hI : ∀ c : Fin 13, I c = (pairEven l r).getD c 0) : stateOfCells I false = pairBlock l r := by
  refine Vector.ext fun i hi ↦ ?_
  rw [getElem_stateOfCells I false i hi, laneLimb_even]
  interval_cases i <;>
    simp [hI, pairEven, digestOdd, digestSib, padLo, closeLo, pairBlock, laneCellIdx, limb_add, limb_zero]

/-- A state's digest in the odd layout is the state's first three cells in that layout. -/
theorem digestOdd_digest320Of (S : KeccakState) (c : Fin 13) (hc : c.val < 3) :
    cellsOfState S true c = (digestOdd (digest320Of S)).getD c 0 := by
  obtain ⟨c, h⟩ := c
  interval_cases c <;> rfl

/-- A cell a `KECCAK` writes has a zero top limb. -/
theorem cellsOfState_top (S : KeccakState) (odd : Bool) (c : Fin 13) :
    (cellsOfState S odd c).limb 2 = 0 := rfl

/-- The node above `l` and `r`. -/
def nodeOf (l r : Digest320) : Digest320 := treeHash (digestBytes l ++ digestBytes r)

theorem nodeOf_eq (l r : Digest320) : nodeOf l r = digest320Of (keccakF1600 (pairBlock l r)) :=
  shake256_320_pair l r

section Keccak

variable {f : KeccakFlags} {ins outs : List E} {l r : Digest320}

/-- **A node's `KECCAK`, the left child as it lies**: reading `pairOdd` in the odd layout and
writing its state in the odd layout, it leaves the node's digest in its first three cells. -/
theorem keccak_pairOdd (h : KeccakHolds f ins outs) (hv : f.val = false) (hodd : f.odd = true)
    (hp : f.place = none) (hs : f.state = true) (ho : f.outOdd = true)
    (hI : ∀ c : Fin 13, cells13 ins c = (pairOdd l r).getD c 0) :
    (∀ j < 3, outs.getD j 0 = (digestOdd (nodeOf l r)).getD j 0) ∧
      ∀ j < 13, (outs.getD j 0).limb 2 = 0 := by
  have hw := h.out_plain hv
  rw [hodd, stateOfCells_pairOdd hI] at hw
  have hc : ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState (keccakF1600 (pairBlock l r)) true c :=
    fun c ↦ by
      have := hw.cell_all hp hs c
      rwa [ho] at this
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hc ⟨j, by omega⟩, nodeOf_eq]
    exact digestOdd_digest320Of _ ⟨j, by omega⟩ hj
  · rw [hc ⟨j, hj⟩]
    exact cellsOfState_top _ _ _

/-- **A node's `KECCAK`, the right child beside its sibling**: reading `pairEven` in the even
layout and writing its state in the odd layout, it leaves the node's digest in its first three
cells. -/
theorem keccak_pairEven (h : KeccakHolds f ins outs) (hv : f.val = false) (hodd : f.odd = false)
    (hp : f.place = none) (hs : f.state = true) (ho : f.outOdd = true)
    (hI : ∀ c : Fin 13, cells13 ins c = (pairEven l r).getD c 0) :
    (∀ j < 3, outs.getD j 0 = (digestOdd (nodeOf l r)).getD j 0) ∧
      ∀ j < 13, (outs.getD j 0).limb 2 = 0 := by
  have hw := h.out_plain hv
  rw [hodd, stateOfCells_pairEven hI] at hw
  have hc : ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState (keccakF1600 (pairBlock l r)) true c :=
    fun c ↦ by
      have := hw.cell_all hp hs c
      rwa [ho] at this
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hc ⟨j, by omega⟩, nodeOf_eq]
    exact digestOdd_digest320Of _ ⟨j, by omega⟩ hj
  · rw [hc ⟨j, hj⟩]
    exact cellsOfState_top _ _ _

end Keccak

/-! ## A path's nodes -/

theorem climbNode_zero (d : Digest320) (q : ℕ) (sibs : List Digest320) : climbNode d q sibs 0 = d :=
  rfl

/-- **A path's node one level up**: the node below hashed with the level's sibling, on the side
the position's bit names. -/
theorem climbNode_succ (d : Digest320) (q : ℕ) {sibs : List Digest320} {r : ℕ}
    (hr : r < sibs.length) :
    climbNode d q sibs (r + 1) =
      if q / 2 ^ r % 2 = 0 then nodeOf (climbNode d q sibs r) sibs[r]
      else nodeOf sibs[r] (climbNode d q sibs r) := by
  have h := climbWithHash_concat treeHash (sibs.take r) d q sibs[r]
  rw [List.length_take, min_eq_left hr.le, ← List.take_succ_eq_append_getElem hr] at h
  exact h

/-- A path's nodes read the first `r` siblings only. -/
theorem climbNode_congr (d : Digest320) (q : ℕ) {sibs sibs' : List Digest320} {r : ℕ}
    (h : sibs.take r = sibs'.take r) : climbNode d q sibs r = climbNode d q sibs' r := by
  unfold climbNode
  rw [h]

end LeanVM.Guest.B1.Pcs

end
