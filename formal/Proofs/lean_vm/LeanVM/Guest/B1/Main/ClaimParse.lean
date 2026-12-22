/-
  LeanVM.Guest.B1.Main.ClaimParse

  A claim read back from its eight cells: the key and the message where `packedClaimCells` puts
  them, so that a claim's cells are the cells of the claim read from them.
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
* `LeanSphincsClaim.ofCells_cells`: a claim's cells read back give
  the claim.
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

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

/-- **A leanSPHINCS claim read back from its cells** is the claim. -/
theorem LeanSphincsClaim.ofCells_cells (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofCells (LeanVM.Guest.Prover.cellsOfBytes c.bytes) = c := by
  rw [LeanSphincsClaim.ofCells, cellsBytesRange_cellsOfBytes c.length_bytes,
    LeanSphincsClaim.ofBytes_bytes]

end

end LeanVM.Node
