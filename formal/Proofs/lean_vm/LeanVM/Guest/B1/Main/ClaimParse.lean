/-
  LeanVM.Guest.B1.Main.ClaimParse

  A claim read back from its eight cells: the key and the message where `packedClaimCells` puts
  them, so that a claim's cells are the cells of the claim read from them. A leanPCS statement read
  back from its three cells.
-/

module

public import Spec.Guest.Prover
public import LeanVM.Guest.ClaimCells
import Common.Codec
import Common.Lanes

/-!
# Claims from their cells

A claim's five cells (`cellsOfBytes c.bytes`, either scheme) hold the claim's `80` bytes, sixteen a
cell, their two low limbs'.

* `LeanXmssClaim.ofCells`, `LeanSphincsClaim.ofCells`: the claim read from cells;
* `LeanXmssClaim.ofCells_cells`, `LeanSphincsClaim.ofCells_cells`: a claim's cells read back give
  the claim;
* `LeanXmssClaim.cells_ofCells`, `LeanSphincsClaim.cells_ofCells`: a claim's cells are the cells of
  the claim read from them;
* `pcsStatementOfCells`, `pcsStatementOfCells_cells`: a leanPCS statement is the first `40` bytes of
  its three cells (`pcsStatementCells`), so its cells read back give the statement;
* `pcsStatementCells_pad`, `pcsStatementBytes_ofCells`: the padding lane of a statement's cells is
  zero, and three cells whose padding lane is zero hold the bytes of the statement read from them.
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.RpmVcv

@[expose] public section

/-- The bytes `[a, b)` of cells, sixteen a cell: its two low limbs'. -/
def cellsBytesRange (cells : List E) (a b : Nat) : List UInt8 :=
  ((cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).drop a).take (b - a)

/-- **The leanXMSS claim of cells**: that of their first `80` bytes. -/
def LeanXmssClaim.ofCells (cells : List E) : LeanXmssClaim :=
  LeanXmssClaim.ofBytes (cellsBytesRange cells 0 80)

/-- **The leanSPHINCS claim of cells**: that of their first `80` bytes. -/
def LeanSphincsClaim.ofCells (cells : List E) : LeanSphincsClaim :=
  LeanSphincsClaim.ofBytes (cellsBytesRange cells 0 80)

/-- The cells of `b`'s `80` bytes hold them. -/
theorem cellsBytesRange_cellsOfBytes {b : List UInt8} (h : b.length = 80) :
    cellsBytesRange (LeanVM.Guest.Prover.cellsOfBytes b) 0 80 = b := by
  rw [← toList_claimOfBytes h, cellsBytesRange, ← cellBytes, cellBytes_claimOfBytes h]
  simp [h]

/-- **A leanXMSS claim read back from its cells** is the claim. -/
theorem LeanXmssClaim.ofCells_cells (c : LeanXmssClaim) :
    LeanXmssClaim.ofCells (LeanVM.Guest.Prover.cellsOfBytes c.bytes) = c := by
  rw [LeanXmssClaim.ofCells, cellsBytesRange_cellsOfBytes c.length_bytes, LeanXmssClaim.ofBytes_bytes]

/-- **A leanSPHINCS claim read back from its cells** is the claim. -/
theorem LeanSphincsClaim.ofCells_cells (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofCells (LeanVM.Guest.Prover.cellsOfBytes c.bytes) = c := by
  rw [LeanSphincsClaim.ofCells, cellsBytesRange_cellsOfBytes c.length_bytes,
    LeanSphincsClaim.ofBytes_bytes]

/-- A leanXMSS claim's cells are the cells of the claim read from them. -/
theorem LeanXmssClaim.cells_ofCells {cells : List E}
    (h : ∃ c : LeanXmssClaim, LeanVM.Guest.Prover.cellsOfBytes c.bytes = cells) :
    LeanVM.Guest.Prover.cellsOfBytes (LeanXmssClaim.ofCells cells).bytes = cells := by
  obtain ⟨c, rfl⟩ := h; rw [LeanXmssClaim.ofCells_cells]

/-- A leanSPHINCS claim's cells are the cells of the claim read from them. -/
theorem LeanSphincsClaim.cells_ofCells {cells : List E}
    (h : ∃ c : LeanSphincsClaim, LeanVM.Guest.Prover.cellsOfBytes c.bytes = cells) :
    LeanVM.Guest.Prover.cellsOfBytes (LeanSphincsClaim.ofCells cells).bytes = cells := by
  obtain ⟨c, rfl⟩ := h; rw [LeanSphincsClaim.ofCells_cells]

/-! ## leanPCS statements -/

/-- **The leanPCS statement of cells**: their first `40` bytes. -/
def pcsStatementOfCells (cells : List E) : LeanPcs.Statement :=
  bytesVector 40 (cellsBytesRange cells 0 40)

/-- The bytes of the three cells of `b`'s `48` bytes are `b`. -/
theorem cellsBytes_cellsOfBytes48 {b : List UInt8} (h : b.length = 48) :
    ((LeanVM.Guest.Prover.cellsOfBytes b).flatMap fun c ↦
      K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)) = b := by
  refine Eq.trans ?_ (lanesBytes_ofFn_leLane b 6 h)
  simp [LeanVM.Guest.Prover.cellsOfBytes, LeanVM.Guest.Prover.cellOfBytes, h, List.range_succ,
    List.ofFn_succ, K.toBytes, lanesBytes, leLane_eq_bytesLane, List.drop_drop, E.limb]

/-- **A leanPCS statement read back from its cells** is the statement. -/
theorem pcsStatementOfCells_cells (s : LeanPcs.Statement) :
    pcsStatementOfCells (LeanVM.Guest.Prover.pcsStatementCells s) = s := by
  rw [pcsStatementOfCells, cellsBytesRange, LeanVM.Guest.Prover.pcsStatementCells,
    cellsBytes_cellsOfBytes48 (length_pcsStatementBytes s), List.drop_zero, pcsStatementBytes,
    List.take_left' (by simp), bytesVector_toList]

/-- The bytes of a zero lane. -/
theorem toBytes_zero : K.toBytes (0 : K) = List.replicate 8 0 := rfl

/-- **The padding lane of a statement's cells is zero**: the second lane of the last cell, the `8`
zero bytes after the statement's `40`. -/
theorem pcsStatementCells_pad (s : LeanPcs.Statement) :
    ((LeanVM.Guest.Prover.pcsStatementCells s).getD 2 0).limb 1 = 0 := by
  have hl := length_pcsStatementBytes s
  have e : (LeanVM.Guest.Prover.pcsStatementCells s).getD 2 0 =
      LeanVM.Guest.Prover.cellOfBytes ((pcsStatementBytes s).drop 32) := by
    simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, hl, List.range_succ]
  have e2 : ((pcsStatementBytes s).drop 32).drop (8 * 1) = List.replicate 8 0 := by
    rw [List.drop_drop, pcsStatementBytes]
    exact List.drop_left' (by simp)
  rw [e]
  show K.ofLane (littleEndianLane ((pcsStatementBytes s).drop 32) 1) = 0
  rw [leLane_eq_bytesLane, e2]
  rfl

/-- **Three cells hold the `48` bytes of the statement read from them** when the last cell's second
lane is zero: a statement in a list is its `40` bytes, then `8` zero bytes. -/
theorem pcsStatementBytes_ofCells {a b c : E} (hc : c.limb 1 = 0) :
    pcsStatementBytes (pcsStatementOfCells [a, b, c]) =
      [a, b, c].flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1) := by
  have hlen : ∀ k : K, (K.toBytes k).length = 8 := fun k ↦ by simp [K.toBytes, wordBytes]
  have e : ([a, b, c].flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)) =
      (K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++ K.toBytes (b.limb 0) ++ K.toBytes (b.limb 1) ++
        K.toBytes (c.limb 0)) ++ List.replicate 8 0 := by
    rw [← toBytes_zero, ← hc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hl : (K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++ K.toBytes (b.limb 0) ++
      K.toBytes (b.limb 1) ++ K.toBytes (c.limb 0)).length = 40 := by
    simp only [List.length_append, hlen]
  rw [pcsStatementBytes, pcsStatementOfCells, cellsBytesRange, e, List.drop_zero, Nat.sub_zero,
    List.take_left' hl, toList_bytesVector (by rw [hl]), List.take_of_length_le (by rw [hl])]

/-- A leanPCS statement's cells determine it. -/
theorem pcsStatementCells_injective :
    Function.Injective LeanVM.Guest.Prover.pcsStatementCells := fun s s' h ↦ by
  rw [← pcsStatementOfCells_cells s, h, pcsStatementOfCells_cells]

end

end LeanVM.Node
