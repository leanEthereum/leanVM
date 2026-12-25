/-
  LeanVM.Guest.B1.Main.ClaimParse

  A claim read back from its eight cells: the key and the message where `packedClaimCells` puts
  them, so that a claim's cells are the cells of the claim read from them. A leanPCS statement read
  back from its five cells.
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
* `LeanSphincsClaim.ofCells_cells`: a claim's cells read back give the claim;
* `pcsStatementOfCells`, `pcsStatementOfCells_cells`, `pcsStatementOfCells_written`: a leanPCS
  statement is the first `40` bytes of its five cells (`pcsStatementCells`), so its cells read back
  give the statement, and so do its first three before any others;
* `pcsStatementCells_pad`, `pcsStatementBytes_ofCells`: the padding of a statement's cells is zero
  (the third cell's second lane, the fourth and fifth cells), and five cells whose padding is zero
  hold the bytes of the statement read from them.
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

/-- **A leanSPHINCS claim read back from its cells** is the claim. -/
theorem LeanSphincsClaim.ofCells_cells (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofCells (LeanVM.Guest.Prover.cellsOfBytes c.bytes) = c := by
  rw [LeanSphincsClaim.ofCells, cellsBytesRange_cellsOfBytes c.length_bytes,
    LeanSphincsClaim.ofBytes_bytes]

/-! ## leanPCS statements -/

/-- **The leanPCS statement of cells**: their first `40` bytes. -/
def pcsStatementOfCells (cells : List E) : LeanPcs.Statement :=
  bytesVector 40 (cellsBytesRange cells 0 40)

/-- The bytes of the five cells of `b`'s `80` bytes are `b`. -/
theorem cellsBytes_cellsOfBytes80 {b : List UInt8} (h : b.length = 80) :
    ((LeanVM.Guest.Prover.cellsOfBytes b).flatMap fun c ↦
      K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)) = b := by
  refine Eq.trans ?_ (lanesBytes_ofFn_leLane b 10 h)
  simp [LeanVM.Guest.Prover.cellsOfBytes, LeanVM.Guest.Prover.cellOfBytes, h, List.range_succ,
    List.ofFn_succ, K.toBytes, lanesBytes, leLane_eq_bytesLane, List.drop_drop, E.limb]

/-- The bytes of the three cells of `b`'s `48` bytes are `b`. -/
theorem cellsBytes_cellsOfBytes48 {b : List UInt8} (h : b.length = 48) :
    ((LeanVM.Guest.Prover.cellsOfBytes b).flatMap fun c ↦
      K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)) = b := by
  refine Eq.trans ?_ (lanesBytes_ofFn_leLane b 6 h)
  simp [LeanVM.Guest.Prover.cellsOfBytes, LeanVM.Guest.Prover.cellOfBytes, h, List.range_succ,
    List.ofFn_succ, K.toBytes, lanesBytes, leLane_eq_bytesLane, List.drop_drop, E.limb]

/-- **A leanPCS statement read back from its first three cells** is the statement, whatever
follows them: they hold its `40` bytes, then eight zero bytes. -/
theorem pcsStatementOfCells_written (s : LeanPcs.Statement) (rest : List E) :
    pcsStatementOfCells
      (LeanVM.Guest.Prover.cellsOfBytes (s.toList ++ List.replicate 8 0) ++ rest) = s := by
  rw [pcsStatementOfCells, cellsBytesRange, List.flatMap_append,
    cellsBytes_cellsOfBytes48 (by simp), List.drop_zero, Nat.sub_zero, List.append_assoc,
    List.take_left' (by simp), bytesVector_toList]

/-- **The leanPCS statement of cells reads their first three alone**: they hold its `40` bytes. -/
theorem pcsStatementOfCells_firstThree (a b c : E) (rest : List E) :
    pcsStatementOfCells (a :: b :: c :: rest) = pcsStatementOfCells [a, b, c] := by
  have hk : ∀ x : K, (K.toBytes x).length = 8 := fun x ↦ by
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [pcsStatementOfCells, pcsStatementOfCells, cellsBytesRange, cellsBytesRange,
    show a :: b :: c :: rest = [a, b, c] ++ rest from rfl, List.flatMap_append, List.drop_zero, List.drop_zero,
    List.take_append_of_le_length (by simp [hk])]

/-- **A leanPCS statement read back from its cells** is the statement. -/
theorem pcsStatementOfCells_cells (s : LeanPcs.Statement) :
    pcsStatementOfCells (LeanVM.Guest.Prover.pcsStatementCells s) = s := by
  rw [pcsStatementOfCells, cellsBytesRange, LeanVM.Guest.Prover.pcsStatementCells,
    cellsBytes_cellsOfBytes80 (length_pcsStatementBytes s), List.drop_zero, pcsStatementBytes,
    List.take_left' (by simp), bytesVector_toList]

/-- The bytes of a zero lane. -/
theorem toBytes_zero : K.toBytes (0 : K) = List.replicate 8 0 := rfl

/-- The bytes of a statement in its list past its fortieth: zeros. -/
theorem drop_pcsStatementBytes (s : LeanPcs.Statement) (k : Nat) :
    (pcsStatementBytes s).drop (40 + k) = List.replicate (40 - k) 0 := by
  rw [pcsStatementBytes, ← List.drop_drop, List.drop_left' (by simp), List.drop_replicate]

/-- **The padding lane of a statement's cells is zero**: the second lane of the third cell, the first
`8` of the `40` zero bytes after the statement's `40`. -/
theorem pcsStatementCells_pad (s : LeanPcs.Statement) :
    ((LeanVM.Guest.Prover.pcsStatementCells s).getD 2 0).limb 1 = 0 := by
  have hl := length_pcsStatementBytes s
  have e : (LeanVM.Guest.Prover.pcsStatementCells s).getD 2 0 =
      LeanVM.Guest.Prover.cellOfBytes ((pcsStatementBytes s).drop 32) := by
    simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, hl, List.range_succ]
  have e2 : ((pcsStatementBytes s).drop 32).drop (8 * 1) = List.replicate 40 0 := by
    rw [List.drop_drop]
    exact drop_pcsStatementBytes s 0
  rw [e]
  show K.ofLane (littleEndianLane ((pcsStatementBytes s).drop 32) 1) = 0
  rw [leLane_eq_bytesLane, e2]
  rfl

/-- **The fourth and fifth cells of a statement's cells are zero**: the last `32` of the `40` zero
bytes after the statement's `40`. -/
theorem pcsStatementCells_zero (s : LeanPcs.Statement) {i : Nat} (hi : i = 3 ∨ i = 4) :
    (LeanVM.Guest.Prover.pcsStatementCells s).getD i 0 = 0 := by
  have hl := length_pcsStatementBytes s
  have e : (LeanVM.Guest.Prover.pcsStatementCells s).getD i 0 =
      LeanVM.Guest.Prover.cellOfBytes ((pcsStatementBytes s).drop (16 * i)) := by
    rcases hi with rfl | rfl <;>
      simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, hl, List.range_succ]
  rw [e]
  rcases hi with rfl | rfl
  · rw [show 16 * 3 = 40 + 8 from rfl, drop_pcsStatementBytes]
    rfl
  · rw [show 16 * 4 = 40 + 24 from rfl, drop_pcsStatementBytes]
    rfl

/-- **Five cells hold the `80` bytes of the statement read from them** when the third cell's second
lane and the last two cells are zero: a statement in a list is its `40` bytes, then `40` zero
bytes. -/
theorem pcsStatementBytes_ofCells {a b c d e : E} (hc : c.limb 1 = 0) (hd : d = 0) (he : e = 0) :
    pcsStatementBytes (pcsStatementOfCells [a, b, c, d, e]) =
      [a, b, c, d, e].flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1) := by
  subst hd he
  have hlen : ∀ k : K, (K.toBytes k).length = 8 := fun k ↦ by simp [K.toBytes, wordBytes]
  have h0 : K.toBytes ((0 : E).limb 0) ++ K.toBytes ((0 : E).limb 1) = List.replicate 16 0 := rfl
  have e : ([a, b, c, 0, 0].flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)) =
      (K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++ K.toBytes (b.limb 0) ++ K.toBytes (b.limb 1) ++
        K.toBytes (c.limb 0)) ++ List.replicate 40 0 := by
    rw [show List.replicate 40 (0 : UInt8) =
        List.replicate 8 0 ++ (List.replicate 16 0 ++ List.replicate 16 0) from rfl, ← toBytes_zero, ← hc, ← h0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hl : (K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++ K.toBytes (b.limb 0) ++
      K.toBytes (b.limb 1) ++ K.toBytes (c.limb 0)).length = 40 := by
    simp only [List.length_append, hlen]
  rw [pcsStatementBytes, pcsStatementOfCells, cellsBytesRange, e, List.drop_zero, Nat.sub_zero,
    List.take_left' hl, toList_bytesVector (by rw [hl]), List.take_of_length_le (by rw [hl])]

end

end LeanVM.Node
