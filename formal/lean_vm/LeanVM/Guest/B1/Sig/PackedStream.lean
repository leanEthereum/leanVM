/-
  LeanVM.Guest.B1.Sig.PackedStream

  The honest prover's packed stream of values (`Prover.packedStream`), byte by byte.
-/

module

public import Statement.LeanVmGuestProver
public import LeanVM.Guest.B1.Sig.KRow
import Mathlib.Tactic.IntervalCases

/-!
# A packed stream, its bytes

`Prover.packedStream values` is the guest's grid of the hash input `P ‖ ADRSc ‖ values`, its 40-byte
prefix zero, padded (`streamPadded`): cell `k` holds the input's bytes `16 k + 40` to `16 k + 55`
(`packedStream_bytes`), so the window of value `i` at byte `2 (i mod 8)` of cells `18 i / 16` and the
next is the value's 18 bytes (`packedStream_window`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Guest

@[expose] public section

/-- The padded input `0^40 ‖ values` a packed stream reads. -/
def streamPadded (values : List UInt8) : List UInt8 :=
  let input := List.replicate 40 0 ++ values
  let blocks := input.length / rate + 1
  ((input ++ List.replicate (blocks * rate + 8 - input.length) 0).modify input.length (· ^^^ padFirst)).modify
    (blocks * rate - 1) (· ^^^ padLast)

theorem k_ofLane_eq {w : UInt64} {a : K} (h : w = a.lane) : K.ofLane w = a := by
  subst h; rfl

theorem toBytes_ofLanes (a b : UInt64) :
    (E.ofLimbs (K.ofLane a) (K.ofLane b)).toBytes = wordBytes a ++ wordBytes b := rfl

/-- **A packed stream's cells' bytes**: cell `k` holds the padded input's bytes `16 k + 40` on. -/
theorem packedStream_bytes (values : List UInt8) {k : ℕ} (hk : k < Prover.streamCells values.length) :
    ((Prover.packedStream values).getD k 0).toBytes =
      (List.range 16).map fun t => (streamPadded values).getD (16 * k + 40 + t) 0 := by
  rw [Prover.packedStream, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  show (E.ofLimbs (K.ofLane (littleEndianLane (streamPadded values) (2 * (k + 3) - 1)))
    (K.ofLane (littleEndianLane (streamPadded values) (2 * (k + 3))))).toBytes = _
  rw [toBytes_ofLanes, wordBytes_eq_map, wordBytes_eq_map]
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  rw [List.getElem_append]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  split
  · rename_i ht
    rw [byteOf_leLane _ _ ht, show 8 * (2 * (k + 3) - 1) + t = 16 * k + 40 + t by omega]
  · rename_i ht
    rw [byteOf_leLane _ _ (by simp at h2; omega), show 8 * (2 * (k + 3)) + (t - 8) = 16 * k + 40 + t by omega]

/-- The padded input's bytes past the prefix and within the values are the values'. -/
theorem streamPadded_getD (values : List UInt8) {j : ℕ} (hj : j < values.length) :
    (streamPadded values).getD (40 + j) 0 = values.getD j 0 := by
  have hlt : 40 + values.length < ((40 + values.length) / rate + 1) * rate := by
    simp only [rate]; omega
  simp only [streamPadded, List.getD_eq_getElem?_getD, List.length_append, List.length_replicate]
  rw [List.getElem?_modify_ne _ _ (by omega), List.getElem?_modify_ne _ _ (by omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
    List.length_replicate, show 40 + j - 40 = j by omega]

/-- **The window of value `i`** in a packed stream of 18-byte values is the value's bytes. -/
theorem packedStream_window (values : List UInt8) {i : ℕ} (hi : 18 * i + 18 ≤ values.length)
    (hc : 18 * i / 16 + 1 < Prover.streamCells values.length) :
    streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((Prover.packedStream values).getD (18 * i / 16) 0)
        ((Prover.packedStream values).getD (18 * i / 16 + 1) 0) = (values.drop (18 * i)).take 18 := by
  unfold streamWindow
  rw [packedStream_bytes values (by omega), packedStream_bytes values hc]
  refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
  simp only [List.length_take, List.length_drop] at h2
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, List.getElem_append]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  split
  · rw [show 16 * (18 * i / 16) + 40 + (2 * (i % 8) + t) = 40 + (18 * i + t) by omega,
      streamPadded_getD _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  · rw [show 16 * (18 * i / 16 + 1) + 40 + (2 * (i % 8) + t - 16) = 40 + (18 * i + t) by omega,
      streamPadded_getD _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]

/-- **The last cell of a stream of 648 bytes holds the padding's first byte** in its high limb. -/
theorem packedStream_cell40 (values : List UInt8) (h : values.length = 648) :
    ((Prover.packedStream values).getD 40 0).limb 1 = K.ofBits 1 := by
  rw [Prover.packedStream, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [h, Prover.streamCells, rate])]
  show (E.ofLimbs (K.ofLane (littleEndianLane (streamPadded values) (2 * (40 + 3) - 1)))
    (K.ofLane (littleEndianLane (streamPadded values) (2 * (40 + 3))))).limb 1 = _
  show K.ofLane (littleEndianLane (streamPadded values) (2 * (40 + 3))) = _
  apply k_ofLane_eq
  apply eq_of_bytes
  intro k hk
  rw [byteOf_leLane _ _ hk]
  have e : ∀ j, 688 ≤ j → j < 696 → (streamPadded values).getD j 0 = if j = 688 then padFirst else 0 := by
    intro j h1 h2
    simp only [streamPadded, List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_append,
      List.length_append, List.length_replicate, h, List.getElem?_replicate, rate]
    by_cases hj : j = 688
    · subst hj; simp
    · simp [hj, show ¬ j < 688 by omega, show j - 688 < 136 by omega, show ¬ 815 = j by omega,
        show ¬ 688 = j by omega]
  rw [e _ (by omega) (by omega)]
  interval_cases k <;> rfl

/-- `n`-byte pieces concatenated: piece `i` is bytes `n i` to `n i + n - 1`. -/
theorem flatMap_drop_take {n : ℕ} (f : ℕ → List UInt8) (hf : ∀ j, (f j).length = n) :
    ∀ m i, i < m → (((List.range m).flatMap f).drop (n * i)).take n = f i
  | 0, _, h => absurd h (by omega)
  | m + 1, i, h => by
    have hl : ((List.range m).flatMap f).length = n * m := by
      clear h
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge i m with hi | hi
    · have h1 : n * i + n ≤ n * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hi
      rw [List.drop_append_of_le_length (by rw [hl]; omega), List.take_append_of_le_length
        (by simp [hl]; omega), flatMap_drop_take f hf m i hi]
    · obtain rfl : i = m := by omega
      rw [List.drop_left' hl, List.take_of_length_le (by simp [hf])]

end
end LeanVM.Guest.B1.Sig
