module

public import Statement.Prover.Execute
import LeanVM.Parameters.Field
import LeanVM.Semantics.Lemmas
import Common.Lanes

/-!
# A stream write's cells

`streamWindow_streamCells`: the window a stream write's two cells hold at its byte is the value
it wrote there.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The two cells a stream write at byte `2c` leaves of the cells `a` and `b`: `value` at bytes
`2c` to `2c + 17`, the others as they were. -/
def streamCells (c : Fin 8) (a b : E) (value : List UInt8) : E × E :=
  let bytes := a.toBytes ++ b.toBytes
  let bytes := bytes.take (2 * c.val) ++ value ++ bytes.drop (2 * c.val + 18)
  let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  (E.ofLimbs (word 0) (word 1), E.ofLimbs (word 2) (word 3))

/-- Bytes `m` to `m + n - 1` of `l`, read one by one. -/
theorem rangeMap_getD (l : List UInt8) (m n : ℕ) (h : m + n ≤ l.length) :
    (List.range n).map (fun k ↦ l.getD (m + k) 0) = (l.drop m).take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m + i < l.length by omega),
    Option.getD_some]

/-- Four lanes of `32` bytes, as two cells, are the bytes. -/
theorem toBytes_words (l : List UInt8) (hl : l.length = 32) :
    (E.ofLimbs (K.ofLane (littleEndianLane l 0)) (K.ofLane (littleEndianLane l 1))).toBytes ++
      (E.ofLimbs (K.ofLane (littleEndianLane l 2)) (K.ofLane (littleEndianLane l 3))).toBytes =
      l := by
  have hw : ∀ i < 4, K.toBytes (K.ofLane (littleEndianLane l i)) = (l.drop (8 * i)).take 8 :=
    fun i hi ↦ by
      rw [K.toBytes, K.lane_ofLane, RpmVcv.wordBytes_leLane, rangeMap_getD l (8 * i) 8 (by omega)]
  have h0 := hw 0 (by omega)
  have h1 := hw 1 (by omega)
  have h2 := hw 2 (by omega)
  have h3 := hw 3 (by omega)
  simp only [E.toBytes, limb_ofLimbs, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3]
  conv_rhs => rw [← List.take_append_drop 8 l, ← List.take_append_drop 8 (l.drop 8),
    ← List.take_append_drop 8 ((l.drop 8).drop 8)]
  simp only [List.drop_drop, List.append_assoc]
  rw [List.take_of_length_le (l := l.drop 24) (by simp; omega)]
  rfl

/-- **A stream write reads back**: its window holds the value it wrote. -/
theorem streamWindow_streamCells (c : Fin 8) (a b : E) {value : List UInt8} (hv : value.length = 18) :
    streamWindow c (streamCells c a b value).1 (streamCells c a b value).2 = value := by
  have hab : (a.toBytes ++ b.toBytes).length = 32 := rfl
  have hc := c.isLt
  unfold streamWindow streamCells
  dsimp only
  rw [toBytes_words _ (by simp [hab, hv]; omega), List.append_assoc,
    List.drop_left' (by simp [hab]; omega), List.take_left' hv]

end

end LeanVM.Prover.Exec
