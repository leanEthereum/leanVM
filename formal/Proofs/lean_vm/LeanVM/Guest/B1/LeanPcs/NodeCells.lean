/-
  LeanVM.Guest.B1.LeanPcs.NodeCells

  A SHAKE256-320 node's three cells, as leanPCS's and LeanDA's trees hold it, and the thirteen cells
  of a node's hash.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Core.Vc
public import LeanVM.Protocol.LeanPcs.Shake
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# A node's cells

leanPCS's and LeanDA's Merkle trees hold a SHAKE256-320 digest as three cells, in the odd layout in
which a `KECCAK` writes it (`digestOdd`, read back by `nodeOfCells`), and hash two children with one
`KECCAK` over the thirteen cells `capPairCells`, SHAKE256's padding among them (`padLo`, `padHi`,
`closeLo`, `closeHi`); the parent is `nodeOf`. Both families' proofs read this module alone for that vocabulary.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak
open _root_.LeanPcs

@[expose] public section

/-! ## A digest's cells -/

/-- A digest in the odd layout, `(0, d0) (d1, d2) (d3, d4)`: a node as a `KECCAK` leaves it. -/
def digestOdd (d : Digest320) : List E :=
  [E.ofLimbs 0 (K.ofLane d[0]) 0, E.ofLimbs (K.ofLane d[1]) (K.ofLane d[2]) 0,
    E.ofLimbs (K.ofLane d[3]) (K.ofLane d[4]) 0]

/-- A node read off its three cells in the odd layout. -/
def nodeOfCells (c0 c1 c2 : E) : Digest320 :=
  #v[c0.c1.lane, c1.c0.lane, c1.c1.lane, c2.c0.lane, c2.c1.lane]

theorem nodeOfCells_digestOdd (d : Digest320) :
    nodeOfCells ((digestOdd d).getD 0 0) ((digestOdd d).getD 1 0) ((digestOdd d).getD 2 0) =
      d := by
  refine Vector.ext fun i hi ↦ ?_
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- Three cells with the limbs of a node's odd layout are the node read off them. -/
theorem digestOdd_nodeOfCells {c0 c1 c2 : E} (h00 : c0.limb 0 = 0) (h02 : c0.limb 2 = 0)
    (h1 : c1.limb 2 = 0) (h2 : c2.limb 2 = 0) :
    digestOdd (nodeOfCells c0 c1 c2) = [c0, c1, c2] := by
  obtain ⟨a0, a1, a2⟩ := c0
  obtain ⟨b0, b1, b2⟩ := c1
  obtain ⟨d0, d1, d2⟩ := c2
  obtain rfl : a0 = 0 := h00
  obtain rfl : a2 = 0 := h02
  obtain rfl : b2 = 0 := h1
  obtain rfl : d2 = 0 := h2
  rfl

/-- A state's digest in the odd layout is the state's first three cells in that layout. -/
theorem digestOdd_digest320Of (S : KeccakState) (c : Fin 13) (hc : c.val < 3) :
    cellsOfState S true c = (digestOdd (digest320Of S)).getD c 0 := by
  obtain ⟨c, h⟩ := c
  interval_cases c <;> rfl

/-- A state's digest in the odd layout is the first three cells a `KECCAK` writes of it in that
layout. -/
theorem digestOdd_digest320Of_cells (O : KeccakState) :
    digestOdd (digest320Of O) =
      [cellsOfState O true 0, cellsOfState O true 1, cellsOfState O true 2] := rfl

/-- A state's cell `c` in the odd layout, zero past its thirteen. -/
def stateCell (S : KeccakState) (c : ℕ) : E := if h : c < 13 then cellsOfState S true ⟨c, h⟩ else 0

theorem stateCell_of_lt (S : KeccakState) {c : ℕ} (h : c < 13) :
    stateCell S c = cellsOfState S true ⟨c, h⟩ := by
  simp [stateCell, h]

/-! ## The padding's cells -/

/-- `LEAN_PCS_PAD`: SHAKE256's suffix `0x1F` at a cell's first byte. -/
def padLo : E := E.ofLimbs (K.ofLane 0x1F) 0 0

/-- `LEAN_PCS_PAD_HI`: the suffix at the first byte of a cell's limb `1`. -/
def padHi : E := E.ofLimbs 0 (K.ofLane 0x1F) 0

/-- `CLOSE`: the padding's last byte `0x80` at the last byte of a cell's limb `0`. -/
def closeLo : E := E.ofLimbs (K.ofLane 0x8000000000000000) 0 0

/-- `LEAN_PCS_CLOSE_HI`: the padding's last byte at a cell's last byte. -/
def closeHi : E := E.ofLimbs 0 (K.ofLane 0x8000000000000000) 0

theorem word_padLo : word 31 0 = padLo := rfl

theorem word_padHi : word 0 31 = padHi := rfl

theorem word_closeLo : word (2 ^ 63) 0 = closeLo := rfl

theorem word_closeHi : word 0 (2 ^ 63) = closeHi := rfl

/-! ## A node's hash -/

/-- The node above `l` and `r`: SHAKE256-320 over Keccak-f[1600] of their `80` bytes. -/
def nodeOf (l r : Digest320) : Digest320 :=
  shake256_320With (M := Id) keccakF1600 (digestBytes l ++ digestBytes r)

/-- A node is Keccak-f[1600] of its pair's block, read to its first five lanes. -/
theorem nodeOf_eq (l r : Digest320) : nodeOf l r = digest320Of (keccakF1600 (pairBlock l r)) :=
  hashPairWith_eq (M := Id) keccakF1600 l r

/-- A node's `KECCAK` with the node on the left: read and written in the odd layout. -/
def shFlagsL : KeccakFlags := { odd := true, outOdd := true, state := true }

/-- A node's `KECCAK` with the node on the right: read in the even layout, written in the odd
one. -/
def shFlagsR : KeccakFlags := { outOdd := true, state := true }

/-- **The thirteen cells of a node's hash**, in the odd layout: the left child as it lies, the
right child's five lanes after it, `0x1F`, and `0x80` in the top byte of the rate's last lane. -/
def capPairCells (l r : Digest320) : List E :=
  digestOdd l ++
    [E.ofLimbs (K.ofLane r[0]) (K.ofLane r[1]) 0, E.ofLimbs (K.ofLane r[2]) (K.ofLane r[3]) 0,
      E.ofLimbs (K.ofLane r[4]) (K.ofBits 31) 0, 0, 0,
      E.ofLimbs 0 (K.ofBits 9223372036854775808) 0, 0, 0, 0, 0]

/-- **The cells of a node's hash hold the state it permutes.** -/
theorem stateOfCells_capPairCells (l r : Digest320) :
    stateOfCells (cells13 (capPairCells l r)) true = pairBlock l r := by
  refine Vector.ext fun i hi ↦ ?_
  have h := lane_stateOfCells_nat (cells13 (capPairCells l r)) true i hi
  have hlane : ∀ S : KeccakState, Keccak.lane S i = S[i] := fun S ↦ by
    simp [Keccak.lane, Array.getD, hi]
  rw [← hlane, h, ← hlane]
  interval_cases i <;> rfl

/-- `y` times a word of `K`, divided by `y`. -/
theorem mul_y_inv_eq {c : E} (h0 : c.limb 0 = 0) (h2 : c.limb 2 = 0) :
    c * y⁻¹ = ofK (c.limb 1) := by
  obtain ⟨a0, a1, a2⟩ := c
  obtain rfl : a0 = 0 := h0
  obtain rfl : a2 = 0 := h2
  rw [ofLimbs_mul_y_inv, zero_add, ofK_eq_ofLimbs]
  rfl

/-- The right child's first two lanes, as `lean_pcs_cap_node` packs them. -/
theorem capCell3 {k3 : E} (h0 : k3.limb 0 = 0) (h2 : k3.limb 2 = 0) (a : K) :
    k3 * word 1 0 1 + word 0 1 * ofK a = E.ofLimbs (k3.limb 1) a 0 := by
  rw [word_y_inv, mul_y_inv_eq h0 h2, word_y, ofK_add_y_mul_ofK]

/-- The right child's next two lanes. -/
theorem capCell4 {k4 : E} (h2 : k4.limb 2 = 0) (a : K) :
    (k4 + ofK (k4.limb 0)) * word 1 0 1 + word 0 1 * ofK a = E.ofLimbs (k4.limb 1) a 0 := by
  rw [word_y_inv, split_hi h2, word_y, ofK_add_y_mul_ofK]

/-- The right child's last lane, beside the padding's first byte. -/
theorem capCell5 {k5 : E} (h2 : k5.limb 2 = 0) :
    (k5 + ofK (k5.limb 0)) * word 1 0 1 + word 0 31 = E.ofLimbs (k5.limb 1) (K.ofBits 31) 0 := by
  rw [word_y_inv, split_hi h2, ofK_eq_ofLimbs, word, add_limbs]
  simp [K.ofBits_zero]

/-- **The cells `lean_pcs_cap_node` hashes are `capPairCells`** of the two children read off their
cells.
-/
theorem capCells_eq {k0 k1 k2 k3 k4 k5 : E} (h00 : k0.limb 0 = 0) (h02 : k0.limb 2 = 0)
    (h1 : k1.limb 2 = 0) (h2 : k2.limb 2 = 0) (h30 : k3.limb 0 = 0) (h32 : k3.limb 2 = 0)
    (h4 : k4.limb 2 = 0) (h5 : k5.limb 2 = 0) :
    [k0, k1, k2, k3 * word 1 0 1 + word 0 1 * ofK (k4.limb 0),
        (k4 + ofK (k4.limb 0)) * word 1 0 1 + word 0 1 * ofK (k5.limb 0),
        (k5 + ofK (k5.limb 0)) * word 1 0 1 + word 0 31, word 0 0, word 0 0,
        word 0 9223372036854775808, word 0 0, word 0 0, word 0 0, word 0 0] =
      capPairCells (nodeOfCells k0 k1 k2) (nodeOfCells k3 k4 k5) := by
  rw [capPairCells, digestOdd_nodeOfCells h00 h02 h1 h2, capCell3 h30 h32, capCell4 h4, capCell5 h5,
    word_zero]
  rfl

end
end LeanVM.Guest.B1.LeanPcs
