/-
  LeanVM.Guest.FreeValue

  The hinted value a two-cell entry of a free stream gives (`hintedValue`): a value's cells (`valueCells`) give
  the value's bytes, and a slot's (`bytesCells`) a value of as many bytes as it holds.
-/

module

public import LeanVM.Guest.ProverGuest
public import Statement.Prover.Execute
import LeanVM.Protocol.Verifier.Load

namespace LeanVM.Guest.ProverGuest

open LeanVM.Parameters LeanVM.Protocol.Verifier

public section

/-- The bytes of a cell read from `16` bytes or more are its first `16`. -/
theorem toBytes_cellOfBytes {b : List UInt8} (h : 16 ≤ b.length) : E.toBytes (Prover.cellOfBytes b) = b.take 16 := by
  rw [cellOfBytes_eq h]
  change K.toBytes (kOfBytes b) ++ K.toBytes (kOfBytes (b.drop 8)) = _
  rw [kBytes_kOfBytes (by omega), kBytes_kOfBytes (by simp; omega), show 16 = 8 + 8 from rfl, List.take_add]

/-- **The hinted value of two cells read from `32` bytes**, zero past the first `n`: their first `18` bytes. -/
theorem hintedValue_cells {b : List UInt8} (h : b.length = 32) {n : ℕ} (hz : ∀ x ∈ b.drop n, x = 0) :
    Prover.Exec.hintedValue (Prover.cellOfBytes b) (Prover.cellOfBytes (b.drop 16)) n =
      some (Vector.ofFn fun i : Fin 18 ↦ b.getD i.val 0) := by
  have hall : E.toBytes (Prover.cellOfBytes b) ++ E.toBytes (Prover.cellOfBytes (b.drop 16)) = b := by
    rw [toBytes_cellOfBytes (by omega), toBytes_cellOfBytes (by simp; omega), ← List.take_add,
      List.take_of_length_le (by omega)]
  have hc : ((b.drop n).all (· == 0)) = true := List.all_eq_true.mpr fun x hx ↦ by simp [hz x hx]
  simp only [Prover.Exec.hintedValue, hall, hc, ↓reduceIte]

/-- The two cells of `bytesCells v`: its 32-byte slot's halves. -/
theorem bytesCells_eq (v : List UInt8) :
    Prover.bytesCells v = [Prover.cellOfBytes (v.take 18 ++ List.replicate (32 - (v.take 18).length) 0),
      Prover.cellOfBytes ((v.take 18 ++ List.replicate (32 - (v.take 18).length) 0).drop 16)] := by
  have hlen : (v.take 18 ++ List.replicate (32 - (v.take 18).length) 0).length = 32 := by
    simp only [List.length_append, List.length_replicate, List.length_take]; omega
  simp only [Prover.bytesCells, Prover.cellsOfBytes, hlen]
  rfl

/-- **A value's slot gives a hinted value of `n` bytes** when the value has at most `n`
(`n` is `18`, or `4` for a counter). -/
theorem hintedValue_bytesCells_isSome {v : List UInt8} {n : ℕ} (hn : (v.take 18).length ≤ n) :
    (Prover.Exec.hintedValue ((Prover.bytesCells v).getD 0 0) ((Prover.bytesCells v).getD 1 0) n).isSome =
      true := by
  have hlen : (v.take 18 ++ List.replicate (32 - (v.take 18).length) 0).length = 32 := by
    simp only [List.length_append, List.length_replicate, List.length_take]; omega
  have hz : ∀ x ∈ (v.take 18 ++ List.replicate (32 - (v.take 18).length) 0).drop n, x = 0 := by
    intro x hx
    rw [List.drop_append, List.drop_eq_nil_of_le hn, List.nil_append] at hx
    exact List.eq_of_mem_replicate (List.mem_of_mem_drop hx)
  rw [bytesCells_eq, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hintedValue_cells hlen hz]
  rfl

/-- **A value's cells give its bytes** as an `18`-byte hinted value. -/
theorem hintedValue_valueCells (v : _root_.HashSig.Digest) :
    Prover.Exec.hintedValue ((Prover.valueCells v).getD 0 0) ((Prover.valueCells v).getD 1 0) 18 =
      some (Vector.ofFn fun i : Fin 18 ↦ (_root_.HashSig.littleEndianBytes 18 v).getD i.val 0) := by
  have hlen : (_root_.HashSig.littleEndianBytes 18 v ++ List.replicate 14 0).length = 32 := by
    simp [_root_.HashSig.littleEndianBytes]
  have hv : Prover.valueCells v = [Prover.cellOfBytes (_root_.HashSig.littleEndianBytes 18 v ++ List.replicate 14 0),
      Prover.cellOfBytes ((_root_.HashSig.littleEndianBytes 18 v ++ List.replicate 14 0).drop 16)] := by
    simp only [Prover.valueCells, Prover.cellsOfBytes, hlen]
    rfl
  have hz : ∀ x ∈ (_root_.HashSig.littleEndianBytes 18 v ++ List.replicate 14 0).drop 18, x = 0 := by
    intro x hx
    rw [List.drop_append_of_le_length (by simp [_root_.HashSig.littleEndianBytes])] at hx
    simpa [_root_.HashSig.littleEndianBytes] using hx
  rw [hv, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hintedValue_cells hlen hz]
  congr 2
  funext i
  have hi : i.val < (_root_.HashSig.littleEndianBytes 18 v).length := by
    simp [_root_.HashSig.littleEndianBytes]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end

end LeanVM.Guest.ProverGuest
