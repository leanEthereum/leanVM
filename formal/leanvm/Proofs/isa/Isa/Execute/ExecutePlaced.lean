module

public import Spec.Isa.Execute
import Common.Field
import Isa.Semantics.Lemmas
import Common.Lanes
import Common.KBits
import Common.KeccakLanes

/-!
# A placed write's cells

`placedBytes_placedCells`: the bytes a placed write's two cells hold at its byte are the value it
wrote there. `placedCells_placedBytes`: conversely, a placed write of the value two cells hold, into
cells holding their other bytes, gives those cells.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics Common Common.Parameters Common.KeccakHash

@[expose] public section

/-- The two cells a placed write at byte `2c` leaves of the cells `a` and `b`: `value` at bytes
`2c` to `2c + 17`, the others as they were. -/
def placedCells (c : Fin 8) (a b : E) (value : List UInt8) : E × E :=
  let bytes := a.toBytes ++ b.toBytes
  let bytes := bytes.take (2 * c.val) ++ value ++ bytes.drop (2 * c.val + 18)
  let word (i : Nat) : K := K.ofLane (KeccakHash.littleEndianLane bytes i)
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

/-- **A placed write reads back**: its bytes are the value it wrote. -/
theorem placedBytes_placedCells (c : Fin 8) (a b : E) {value : List UInt8}
    (hv : value.length = 18) :
    placedBytes c (placedCells c a b value).1 (placedCells c a b value).2 = value := by
  have hab : (a.toBytes ++ b.toBytes).length = 32 := rfl
  have hc := c.isLt
  unfold placedBytes placedCells
  dsimp only
  rw [toBytes_words _ (by simp [hab, hv]; omega), List.append_assoc,
    List.drop_left' (by simp [hab]; omega), List.take_left' hv]

theorem eToBytes_length (x : E) : x.toBytes.length = 16 := rfl

/-- A word is its bytes. -/
theorem eToBytes_injective {x y : E} (h : x.toBytes = y.toBytes) : x = y := by
  obtain ⟨h0, h1⟩ := List.append_inj h rfl
  rw [← ofLimbs_limb x, ← ofLimbs_limb y,
    Common.Parameters.K.lane_injective (wordBytes_injective h0),
    Common.Parameters.K.lane_injective (wordBytes_injective h1)]

/-- **A placed write of two cells' value into cells holding their other bytes gives the two
cells.** -/
theorem placedCells_placedBytes (c : Fin 8) {a b a' b' : E}
    (h1 : (a'.toBytes ++ b'.toBytes).take (2 * c.val) = (a.toBytes ++ b.toBytes).take (2 * c.val))
    (h2 : (a'.toBytes ++ b'.toBytes).drop (2 * c.val + 18) =
      (a.toBytes ++ b.toBytes).drop (2 * c.val + 18)) :
    placedCells c a b (placedBytes c a' b') = (a', b') := by
  have hc := c.isLt
  have hab : (a'.toBytes ++ b'.toBytes).length = 32 := rfl
  have hl : (placedCells c a b (placedBytes c a' b')).1.toBytes ++
      (placedCells c a b (placedBytes c a' b')).2.toBytes = a'.toBytes ++ b'.toBytes := by
    unfold placedCells
    dsimp only
    rw [toBytes_words _ (by simp only [placedBytes, List.length_append, List.length_take,
      List.length_drop, eToBytes_length]; omega), ← h1, ← h2]
    unfold placedBytes
    conv_rhs => rw [← List.take_append_drop (2 * c.val) (a'.toBytes ++ b'.toBytes),
      ← List.take_append_drop 18 ((a'.toBytes ++ b'.toBytes).drop (2 * c.val))]
    rw [List.drop_drop, List.append_assoc]
  obtain ⟨e1, e2⟩ := List.append_inj hl rfl
  exact Prod.ext (eToBytes_injective e1) (eToBytes_injective e2)

end

end LeanVM.Prover.Exec
