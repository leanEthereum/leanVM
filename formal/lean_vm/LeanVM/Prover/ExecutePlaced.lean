module

public import Statement.Prover.Execute
import LeanVM.Parameters.Field
import LeanVM.Semantics.Lemmas
import Common.Lanes
import Common.KBits
import LeanVM.Protocol.KeccakHash
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Semantics.KeccakCells

/-!
# A placed write's cells

A placed write reads and writes the sixteen bytes of each cell's limbs `0` and `1` (`lowBytes`) and
writes limb `2` zero. `placedBytes_placedWrite`: the bytes a placed write's cells hold at its byte
are the value it wrote there. `placedWrite_placedBytes`: conversely, a placed write of the value
some cells hold, their limbs `2` zero, into cells holding their other bytes, gives those cells.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The sixteen bytes of a word's limbs `0` and `1`: those a placed write reads and writes. -/
def lowBytes (x : E) : List UInt8 := K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)

/-- The cells a placed write at byte `2c` leaves of the cells `cells`: `value` at bytes `2c` on of
their limbs `0` and `1`, the others as they were, limb `2` zero. -/
def placedWrite (c : Fin 8) (cells : List E) (value : List UInt8) : List E :=
  let bytes := cells.flatMap lowBytes
  let bytes := bytes.take (2 * c.val) ++ value ++ bytes.drop (2 * c.val + keccakValueBytes)
  let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  (List.range cells.length).map fun k ↦ E.ofLimbs (word (2 * k)) (word (2 * k + 1)) 0

theorem placedBytes_eq (c : Fin 8) (cells : List E) :
    placedBytes c cells = ((cells.flatMap lowBytes).drop (2 * c.val)).take keccakValueBytes := rfl

theorem placedWrite_length (c : Fin 8) (cells : List E) (value : List UInt8) :
    (placedWrite c cells value).length = cells.length := by
  simp [placedWrite]

theorem placedWrite_limb_two (c : Fin 8) (cells : List E) (value : List UInt8) :
    ∀ x ∈ placedWrite c cells value, x.limb 2 = 0 := by
  intro x hx
  simp only [placedWrite, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  simp

theorem lowBytes_length (x : E) : (lowBytes x).length = 16 := rfl

/-- Bytes `m` to `m + n - 1` of `l`, read one by one. -/
theorem rangeMap_getD (l : List UInt8) (m n : ℕ) (h : m + n ≤ l.length) :
    (List.range n).map (fun k ↦ l.getD (m + k) 0) = (l.drop m).take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m + i < l.length by omega),
    Option.getD_some]

theorem flatMap_lowBytes_length (cells : List E) :
    (cells.flatMap lowBytes).length = 16 * cells.length := by
  induction cells with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, lowBytes_length, ih,
      List.length_cons]; omega

/-- Byte `m` of lane `j` of a list of bytes is its byte `8j + m`. -/
theorem byteOf_leLane (l : List UInt8) (j : ℕ) {m : ℕ} (hm : m < 8) :
    byteOf (littleEndianLane l j) m = l.getD (8 * j + m) 0 := by
  have h := congrArg (·.getD m 0) (RpmVcv.wordBytes_leLane l j)
  simp only [wordBytes_eq_map] at h
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ (by simpa using hm)]
    at h
  simpa using h

/-- Cells whose limbs `0` and `1` are the lanes of a list of bytes hold the bytes. -/
theorem lowBytes_flatMap_words (l : List UInt8) (n : ℕ) (hl : l.length = 16 * n) :
    ((List.range n).map fun k ↦ E.ofLimbs (K.ofLane (littleEndianLane l (2 * k)))
      (K.ofLane (littleEndianLane l (2 * k + 1))) 0).flatMap lowBytes = l := by
  have hlen : (((List.range n).map fun k ↦ E.ofLimbs (K.ofLane (littleEndianLane l (2 * k)))
      (K.ofLane (littleEndianLane l (2 * k + 1))) 0).flatMap lowBytes).length = 16 * n := by
    rw [flatMap_lowBytes_length]; simp
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 16 * n
  · have e : ((List.range n).map fun k ↦ E.ofLimbs (K.ofLane (littleEndianLane l (2 * k)))
        (K.ofLane (littleEndianLane l (2 * k + 1))) 0).flatMap lowBytes =
        ((List.range n).map fun k ↦ E.ofLimbs (K.ofLane (littleEndianLane l (2 * k)))
        (K.ofLane (littleEndianLane l (2 * k + 1))) 0).flatMap
          fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1) := rfl
    rw [e, getElem?_flatMap_limbs _ i (by simpa using hi)]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
    split_ifs with h8
    · simp only [limb_ofLimbs, Matrix.cons_val_zero, K.lane_ofLane]
      rw [byteOf_leLane (m := i % 8) _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      congr 2
      omega
    · simp only [limb_ofLimbs, Matrix.cons_val_one, Matrix.cons_val_zero, K.lane_ofLane]
      rw [byteOf_leLane (m := i % 8) _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      congr 2
      omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **A placed write reads back**: its bytes are the value it wrote. -/
theorem placedBytes_placedWrite (c : Fin 8) (cells : List E) {value : List UInt8}
    (hv : value.length = keccakValueBytes) (hn : 2 * c.val + keccakValueBytes ≤ 16 * cells.length) :
    placedBytes c (placedWrite c cells value) = value := by
  rw [placedBytes_eq]
  unfold placedWrite
  dsimp only
  rw [lowBytes_flatMap_words _ _ (by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      flatMap_lowBytes_length]
    omega), List.append_assoc,
    List.drop_left' (by rw [List.length_take, flatMap_lowBytes_length]; omega),
    List.take_left' hv]

/-- A word with limb `2` zero is its low bytes. -/
theorem lowBytes_injective {x y : E} (hx : x.limb 2 = 0) (hy : y.limb 2 = 0)
    (h : lowBytes x = lowBytes y) : x = y := by
  obtain ⟨h0, h1⟩ := List.append_inj h rfl
  rw [← ofLimbs_limb x, ← ofLimbs_limb y, K.lane_injective (wordBytes_injective h0),
    K.lane_injective (wordBytes_injective h1), hx, hy]

/-- Cells whose low bytes and limbs `2` are those of others are the others. -/
theorem flatMap_lowBytes_injective : ∀ {l l' : List E}, l.length = l'.length →
    (∀ x ∈ l, x.limb 2 = 0) → (∀ x ∈ l', x.limb 2 = 0) → l.flatMap lowBytes = l'.flatMap lowBytes →
    l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _, _ => absurd hl (by simp)
  | x :: xs, y :: ys, hl, hx, hy, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [lowBytes_length, lowBytes_length])
    rw [lowBytes_injective (hx x List.mem_cons_self) (hy y List.mem_cons_self) h1,
      flatMap_lowBytes_injective (by simpa using hl) (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)) h2]

/-- **A placed write of some cells' value into cells holding their other bytes gives the cells**,
their limbs `2` zero. -/
theorem placedWrite_placedBytes (c : Fin 8) {cells cells' : List E}
    (hlen : cells'.length = cells.length)
    (h2 : ∀ x ∈ cells', x.limb 2 = 0)
    (h1 : (cells'.flatMap lowBytes).take (2 * c.val) = (cells.flatMap lowBytes).take (2 * c.val))
    (h3 : (cells'.flatMap lowBytes).drop (2 * c.val + keccakValueBytes) =
      (cells.flatMap lowBytes).drop (2 * c.val + keccakValueBytes)) :
    placedWrite c cells (placedBytes c cells') = cells' := by
  have hl' : (cells'.flatMap lowBytes).length = 16 * cells.length := by
    rw [flatMap_lowBytes_length, hlen]
  have hb : (cells.flatMap lowBytes).take (2 * c.val) ++ placedBytes c cells' ++
      (cells.flatMap lowBytes).drop (2 * c.val + keccakValueBytes) = cells'.flatMap lowBytes := by
    rw [← h1, ← h3, placedBytes_eq]
    conv_rhs => rw [← List.take_append_drop (2 * c.val) (cells'.flatMap lowBytes),
      ← List.take_append_drop keccakValueBytes ((cells'.flatMap lowBytes).drop (2 * c.val))]
    rw [List.drop_drop, List.append_assoc]
  refine flatMap_lowBytes_injective (by simp [placedWrite_length, hlen]) (placedWrite_limb_two c cells _)
    h2 ?_
  unfold placedWrite
  dsimp only
  rw [hb, lowBytes_flatMap_words _ _ (by rw [hl'])]

end

end LeanVM.Prover.Exec
