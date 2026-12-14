module

public import Statement.Prover.Execute
import LeanVM.Parameters.Field
import LeanVM.Semantics.Lemmas
import Common.Lanes
import Common.KBits
import LeanVM.Protocol.KeccakHash

/-!
# A placed write's cells

A placed write reads and writes the sixteen bytes of each cell's limbs `0` and `1` (`lowBytes`) and
writes limb `2` zero. `placedBytes_placedCells`: the bytes a placed write's two cells hold at its
byte are the value it wrote there. `placedCells_placedBytes`: conversely, a placed write of the
value two cells hold, their limbs `2` zero, into cells holding their other bytes, gives those
cells.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The sixteen bytes of a word's limbs `0` and `1`: those a placed write reads and writes. -/
def lowBytes (x : E) : List UInt8 := K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)

/-- The two cells a placed write at byte `2c` leaves of the cells `a` and `b`: `value` at bytes
`2c` to `2c + 17` of their limbs `0` and `1`, the others as they were, limb `2` zero. -/
def placedCells (c : Fin 8) (a b : E) (value : List UInt8) : E × E :=
  let bytes := lowBytes a ++ lowBytes b
  let bytes := bytes.take (2 * c.val) ++ value ++ bytes.drop (2 * c.val + 18)
  let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  (E.ofLimbs (word 0) (word 1) 0, E.ofLimbs (word 2) (word 3) 0)

theorem placedBytes_eq (c : Fin 8) (a b : E) :
    placedBytes c a b = ((lowBytes a ++ lowBytes b).drop (2 * c.val)).take 18 := by
  simp only [placedBytes, lowBytes, List.append_assoc]

theorem placedCells_limb_two_fst (c : Fin 8) (a b : E) (value : List UInt8) :
    (placedCells c a b value).1.limb 2 = 0 := by
  simp [placedCells]

theorem placedCells_limb_two_snd (c : Fin 8) (a b : E) (value : List UInt8) :
    (placedCells c a b value).2.limb 2 = 0 := by
  simp [placedCells]

theorem lowBytes_length (x : E) : (lowBytes x).length = 16 := rfl

/-- Bytes `m` to `m + n - 1` of `l`, read one by one. -/
theorem rangeMap_getD (l : List UInt8) (m n : ℕ) (h : m + n ≤ l.length) :
    (List.range n).map (fun k ↦ l.getD (m + k) 0) = (l.drop m).take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m + i < l.length by omega),
    Option.getD_some]

/-- Four lanes of `32` bytes, as two cells' limbs `0` and `1`, are the bytes. -/
theorem lowBytes_words (l : List UInt8) (hl : l.length = 32) :
    lowBytes (E.ofLimbs (K.ofLane (littleEndianLane l 0)) (K.ofLane (littleEndianLane l 1)) 0) ++
      lowBytes (E.ofLimbs (K.ofLane (littleEndianLane l 2)) (K.ofLane (littleEndianLane l 3)) 0) =
      l := by
  have hw : ∀ i < 4, K.toBytes (K.ofLane (littleEndianLane l i)) = (l.drop (8 * i)).take 8 :=
    fun i hi ↦ by
      rw [K.toBytes, K.lane_ofLane, RpmVcv.wordBytes_leLane, rangeMap_getD l (8 * i) 8 (by omega)]
  have h0 := hw 0 (by omega)
  have h1 := hw 1 (by omega)
  have h2 := hw 2 (by omega)
  have h3 := hw 3 (by omega)
  simp only [lowBytes, limb_ofLimbs, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3]
  conv_rhs => rw [← List.take_append_drop 8 l, ← List.take_append_drop 8 (l.drop 8),
    ← List.take_append_drop 8 ((l.drop 8).drop 8)]
  simp only [List.drop_drop, List.append_assoc]
  rw [List.take_of_length_le (l := l.drop 24) (by simp; omega)]
  rfl

/-- **A placed write reads back**: its bytes are the value it wrote. -/
theorem placedBytes_placedCells (c : Fin 8) (a b : E) {value : List UInt8}
    (hv : value.length = 18) :
    placedBytes c (placedCells c a b value).1 (placedCells c a b value).2 = value := by
  have hab : (lowBytes a ++ lowBytes b).length = 32 := rfl
  have hc := c.isLt
  rw [placedBytes_eq]
  unfold placedCells
  dsimp only
  rw [lowBytes_words _ (by simp [hab, hv]; omega), List.append_assoc,
    List.drop_left' (by simp [hab]; omega), List.take_left' hv]

/-- A word with limb `2` zero is its low bytes. -/
theorem lowBytes_injective {x y : E} (hx : x.limb 2 = 0) (hy : y.limb 2 = 0)
    (h : lowBytes x = lowBytes y) : x = y := by
  obtain ⟨h0, h1⟩ := List.append_inj h rfl
  rw [← ofLimbs_limb x, ← ofLimbs_limb y, K.lane_injective (wordBytes_injective h0),
    K.lane_injective (wordBytes_injective h1), hx, hy]

/-- **A placed write of two cells' value into cells holding their other bytes gives the two
cells**, their limbs `2` zero. -/
theorem placedCells_placedBytes (c : Fin 8) {a b a' b' : E} (ha : a'.limb 2 = 0)
    (hb : b'.limb 2 = 0)
    (h1 : (lowBytes a' ++ lowBytes b').take (2 * c.val) = (lowBytes a ++ lowBytes b).take (2 * c.val))
    (h2 : (lowBytes a' ++ lowBytes b').drop (2 * c.val + 18) =
      (lowBytes a ++ lowBytes b).drop (2 * c.val + 18)) :
    placedCells c a b (placedBytes c a' b') = (a', b') := by
  have hc := c.isLt
  have hab : (lowBytes a' ++ lowBytes b').length = 32 := rfl
  have hl : lowBytes (placedCells c a b (placedBytes c a' b')).1 ++
      lowBytes (placedCells c a b (placedBytes c a' b')).2 = lowBytes a' ++ lowBytes b' := by
    unfold placedCells
    dsimp only
    rw [lowBytes_words _ (by simp only [placedBytes_eq, List.length_append, List.length_take,
      List.length_drop, lowBytes_length]; omega), ← h1, ← h2, placedBytes_eq]
    conv_rhs => rw [← List.take_append_drop (2 * c.val) (lowBytes a' ++ lowBytes b'),
      ← List.take_append_drop 18 ((lowBytes a' ++ lowBytes b').drop (2 * c.val))]
    rw [List.drop_drop, List.append_assoc]
  obtain ⟨e1, e2⟩ := List.append_inj hl rfl
  exact Prod.ext (lowBytes_injective (placedCells_limb_two_fst ..) ha e1)
    (lowBytes_injective (placedCells_limb_two_snd ..) hb e2)

end

end LeanVM.Prover.Exec
