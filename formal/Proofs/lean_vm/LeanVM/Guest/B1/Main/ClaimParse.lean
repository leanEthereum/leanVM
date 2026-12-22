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
  its three cells (`pcsStatementCells`), so its cells read back give the statement.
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

/-- A leanPCS statement's cells determine it. -/
theorem pcsStatementCells_injective :
    Function.Injective LeanVM.Guest.Prover.pcsStatementCells := fun s s' h ↦ by
  rw [← pcsStatementOfCells_cells s, h, pcsStatementOfCells_cells]

end

end LeanVM.Node
