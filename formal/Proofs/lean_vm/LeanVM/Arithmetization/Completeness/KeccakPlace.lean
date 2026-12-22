/-
  LeanVM.Arithmetization.Completeness.KeccakPlace

  A placed write's cells are the limbs the `KECCAK` table writes: the value's windows and the fill
  limbs the honest prover reads off the cells.
-/

module

public import LeanVM.Semantics.KeccakCells
public import Spec.Prover.Witness
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Common.FieldLaws
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
public meta import LeanVM.Semantics.KeccakBytes
public meta import Spec.Prover.Witness

@[expose] public section

/-!
# A placed write's cells

A placed write at byte `2c` puts the `20`-byte value at bytes `2c` to `2c + 19` of the `placedCells`
cells at `[g^k · o_out]` (`placedBytes`); the other bytes are the cells' own. The `KECCAK` table
writes the cells as `placeLimb`s (`writeCell`): limbs wholly below or past the value are the fills
`fill_b` and `fill_a`, a limb the value starts or ends in is the output's window with the cell's
own bytes `part_b` and `part_a` added, which the honest prover reads off the cells
(`LeanVM.Prover.placeFills`). `writtenCell_eq` says the two agree: the cells a placed write leaves
are `writeCell`, byte by byte.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Prover (placeFills lowBytes)

theorem byteOf_lowBytes {o k : ℕ} (ho : o ≤ 8) (hk : k < 8) :
    byteOf (lowBytes o) k = if k < o then 255 else 0 := by
  interval_cases o <;> interval_cases k <;> native_decide

theorem byteOf_not_lowBytes {o k : ℕ} (ho : o ≤ 8) (hk : k < 8) :
    byteOf (~~~lowBytes o) k = if k < o then 0 else 255 := by
  interval_cases o <;> interval_cases k <;> native_decide

theorem UInt8.and_ff' (x : UInt8) : x &&& 255 = x := by revert x; native_decide

theorem UInt8.and_zero' (x : UInt8) : x &&& 0 = 0 := by revert x; native_decide

theorem UInt8.zero_xor' (x : UInt8) : 0 ^^^ x = x := by revert x; native_decide

theorem UInt8.xor_zero' (x : UInt8) : x ^^^ 0 = x := by revert x; native_decide

theorem byteOf_mask16 : ∀ j < 8, byteOf 65535 j = if j < 2 then 255 else 0 := by native_decide

theorem byteOf_mask32 : ∀ j < 8, byteOf 4294967295 j = if j < 4 then 255 else 0 := by native_decide

theorem byteOf_mask48 : ∀ j < 8, byteOf 281474976710655 j = if j < 6 then 255 else 0 := by native_decide

/-- A part masked to its low bytes keeps them. -/
theorem byteOf_part_low (x : UInt64) {j : ℕ} (hj : j < 8) :
    (j < 2 → byteOf (x &&& 65535) j = byteOf x j) ∧
      (j < 4 → byteOf (x &&& 4294967295) j = byteOf x j) ∧
      (j < 6 → byteOf (x &&& 281474976710655) j = byteOf x j) :=
  ⟨fun h ↦ by simp only [byteOf_and, byteOf_mask16 j hj, h, ↓reduceIte, UInt8.and_ff'],
    fun h ↦ by simp only [byteOf_and, byteOf_mask32 j hj, h, ↓reduceIte, UInt8.and_ff'],
    fun h ↦ by simp only [byteOf_and, byteOf_mask48 j hj, h, ↓reduceIte, UInt8.and_ff']⟩

/-- A part less its low bytes keeps the bytes past them. -/
theorem byteOf_part_high (x : UInt64) {j : ℕ} (hj : j < 8) :
    (2 ≤ j → byteOf (x ^^^ (x &&& 65535)) j = byteOf x j) ∧
      (4 ≤ j → byteOf (x ^^^ (x &&& 4294967295)) j = byteOf x j) ∧
      (6 ≤ j → byteOf (x ^^^ (x &&& 281474976710655)) j = byteOf x j) :=
  ⟨fun h ↦ by
      simp only [byteOf_xor, byteOf_and, byteOf_mask16 j hj, show ¬ j < 2 by omega, ↓reduceIte,
        UInt8.and_zero', UInt8.xor_zero'],
    fun h ↦ by
      simp only [byteOf_xor, byteOf_and, byteOf_mask32 j hj, show ¬ j < 4 by omega, ↓reduceIte,
        UInt8.and_zero', UInt8.xor_zero'],
    fun h ↦ by
      simp only [byteOf_xor, byteOf_and, byteOf_mask48 j hj, show ¬ j < 6 by omega, ↓reduceIte,
        UInt8.and_zero', UInt8.xor_zero']⟩

/-- **A placed write's limb below the value** holds the cell's own bytes `part_b` there: byte `j` of
limb `k` of a write at the even byte `o`, when `8k + j < o` in the limb the value starts in. -/
theorem byteOf_placeLimb_below (S L : KeccakState) (F pb pa fb fa : K) {o k j : ℕ} (he : o % 2 = 0)
    (hj : j < 8) (h1 : 8 * k < o) (h1' : o < 8 * k + 8) (h2 : 8 * k + j < o) :
    byteOf (placeLimb (outputWordK S) (inputWordK L F pb pa) fb fa pa o k).lane j =
      byteOf pb.lane j := by
  unfold placeLimb
  simp only [keccakValueBytes]
  have n1 : ¬ 8 * k + 8 ≤ o := by omega
  have n2 : ¬ o + 20 ≤ 8 * k := by omega
  have n3 : 8 * k + 8 ≤ o + 20 := by omega
  have n4 : ¬ o ≤ 8 * k := by omega
  simp only [n1, n2, n3, n4, ↓reduceIte]
  have hs : ((8 * k : ℤ) - o) ∈ valueOffsets := by
    simp only [valueOffsets, List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [Semantics.K.lane_add, Semantics.K.lane_add, byteOf_xor, byteOf_xor, outputWordK_window S hs,
    K.lane_ofLane, byteOf_valueWindow _ _ hj]
  have hc : ¬ (0 ≤ (8 * k : ℤ) - o + j ∧ (8 * k : ℤ) - o + j < 20) := by omega
  simp only [hc, ↓reduceIte, Semantics.K.lane_zero, byteOf_zero, UInt8.xor_zero', UInt8.zero_xor']
  obtain ⟨p1, p2, p3, -⟩ := inputWordK_parts L F pb pa
  obtain ⟨m1, m2, m3⟩ := byteOf_part_low pb.lane hj
  have : o - 8 * k = 2 ∨ o - 8 * k = 4 ∨ o - 8 * k = 6 := by omega
  rcases this with e | e | e <;> rw [e]
  · rw [show iwPartLo + 2 / 2 - 1 = iwPartLo by omega, p1, K.lane_ofLane]; exact m1 (by omega)
  · rw [show iwPartLo + 4 / 2 - 1 = iwPartLo + 1 by omega, p2, K.lane_ofLane]; exact m2 (by omega)
  · rw [show iwPartLo + 6 / 2 - 1 = iwPartLo + 2 by omega, p3, K.lane_ofLane]; exact m3 (by omega)

/-- **A placed write's limb past the value** holds the cell's own bytes `part_a` there: byte `j` of
limb `k` of a write at the even byte `o`, when `o + 20 ≤ 8k + j` in the limb the value ends in. -/
theorem byteOf_placeLimb_above (S L : KeccakState) (F pb pa fb fa : K) {o k j : ℕ} (he : o % 2 = 0)
    (hj : j < 8) (h1 : 8 * k < o + 20) (h1' : o + 20 < 8 * k + 8) (h2 : o + 20 ≤ 8 * k + j) :
    byteOf (placeLimb (outputWordK S) (inputWordK L F pb pa) fb fa pa o k).lane j =
      byteOf pa.lane j := by
  unfold placeLimb
  simp only [keccakValueBytes]
  have n1 : ¬ 8 * k + 8 ≤ o := by omega
  have n2 : ¬ o + 20 ≤ 8 * k := by omega
  have n3 : ¬ 8 * k + 8 ≤ o + 20 := by omega
  have n4 : o ≤ 8 * k := by omega
  simp only [n1, n2, n3, n4, ↓reduceIte]
  have hs : ((8 * k : ℤ) - o) ∈ valueOffsets := by
    simp only [valueOffsets, List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [Semantics.K.lane_add, Semantics.K.lane_add, byteOf_xor, byteOf_xor, outputWordK_window S hs, K.lane_ofLane,
    byteOf_valueWindow _ _ hj]
  have hc : ¬ (0 ≤ (8 * k : ℤ) - o + j ∧ (8 * k : ℤ) - o + j < 20) := by omega
  simp only [hc, ↓reduceIte, Semantics.K.lane_zero, byteOf_zero, UInt8.xor_zero', UInt8.zero_xor']
  obtain ⟨-, -, -, p4, p5, p6⟩ := inputWordK_parts L F pb pa
  obtain ⟨m1, m2, m3⟩ := byteOf_part_high pa.lane hj
  have : o + 20 - 8 * k = 2 ∨ o + 20 - 8 * k = 4 ∨ o + 20 - 8 * k = 6 := by omega
  rcases this with e | e | e <;> rw [e]
  · rw [show iwPartLo + 3 + 2 / 2 - 1 = iwPartLo + 3 by omega, p4, K.lane_ofLane]
    exact m1 (by omega)
  · rw [show iwPartLo + 3 + 4 / 2 - 1 = iwPartLo + 4 by omega, p5, K.lane_ofLane]
    exact m2 (by omega)
  · rw [show iwPartLo + 3 + 6 / 2 - 1 = iwPartLo + 5 by omega, p6, K.lane_ofLane]
    exact m3 (by omega)

/-- The lanes of the limbs `0` and `1` of cells, as `keccakFills` reads them. -/
def cellLaneList (cells : List E) : List UInt64 :=
  cells.flatMap fun x ↦ [(x.limb 0).lane, (x.limb 1).lane]

/-- **The fills of a placed write** are the cells' own limbs: with `o = 2c`, `fill_b` is a limb
wholly below the value, `fill_a` one wholly past it, `part_b` the limb the value starts in less the
value's bytes, `part_a` the limb it ends in less them. -/
theorem placeFills_spec (pc : Fin 8) (ls : List UInt64) (hl : ls.length = 2 * placedCells pc)
    {fb pb pa fa : UInt64} (h : placeFills (2 * pc.val) ls = (fb, pb, pa, fa)) :
    (∀ (k : ℕ) (hk : k < ls.length), 8 * k + 8 ≤ 2 * pc.val → fb = ls[k]) ∧
    (∀ (k : ℕ) (hk : k < ls.length), 2 * pc.val + 20 ≤ 8 * k → fa = ls[k]) ∧
    (∀ (k : ℕ) (hk : k < ls.length), 8 * k < 2 * pc.val → 2 * pc.val < 8 * k + 8 →
      pb = ls[k] &&& lowBytes (2 * pc.val - 8 * k)) ∧
    (∀ (k : ℕ) (hk : k < ls.length), 8 * k < 2 * pc.val + 20 → 2 * pc.val + 20 < 8 * k + 8 →
      pa = ls[k] &&& ~~~lowBytes (2 * pc.val + 20 - 8 * k)) := by
  obtain ⟨pc, hpc⟩ := pc
  interval_cases pc <;>
  rcases ls with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, ls⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [placedCells, placedCellsAt, keccakValueBytes] at hl <;>
  simp [placeFills, keccakValueBytes, List.zipIdx] at h <;>
  (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;> simp at hk <;>
    interval_cases k <;> simp [lowBytes])

/-- Limb `k` of cells: limb `k % 2` of cell `k / 2`. -/
def cellLimb (cells : List E) (k : ℕ) : K :=
  if k % 2 = 0 then (cells.getD (k / 2) 0).limb 0 else (cells.getD (k / 2) 0).limb 1

theorem cellLaneList_getElem? (cells : List E) (k : ℕ) :
    (cellLaneList cells)[k]? =
      if k / 2 < cells.length then some (cellLimb cells k).lane else none := by
  induction cells generalizing k with
  | nil => simp [cellLaneList]
  | cons x xs ih =>
    unfold cellLaneList at ih ⊢
    rw [List.flatMap_cons]
    match k with
    | 0 => simp [cellLimb]
    | 1 => simp [cellLimb]
    | k + 2 =>
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
      rw [ih k]
      simp only [show (k + 2) / 2 = k / 2 + 1 by omega, cellLimb,
        show (k + 2) % 2 = k % 2 by omega, List.getD_cons_succ, Nat.add_lt_add_iff_right]

theorem cellLaneList_length (cells : List E) : (cellLaneList cells).length = 2 * cells.length := by
  induction cells with
  | nil => rfl
  | cons x xs ih => simp [cellLaneList] at ih ⊢; omega

theorem cellLaneList_getElem (cells : List E) {k : ℕ} (hk : k < (cellLaneList cells).length) :
    (cellLaneList cells)[k] = (cellLimb cells k).lane := by
  have := cellLaneList_getElem? cells k
  rw [List.getElem?_eq_getElem hk] at this
  rw [cellLaneList_length] at hk
  simp only [show k / 2 < cells.length by omega, ↓reduceIte] at this
  exact Option.some.inj this

/-- The bytes of cells' limbs `0` and `1`, byte by byte: byte `i % 8` of limb `i / 8`. -/
theorem bytes_getElem? (cells : List E) {i : ℕ} (hi : i < 16 * cells.length) :
    (cells.flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1))[i]? =
      some (byteOf (cellLimb cells (i / 8)).lane (i % 8)) := by
  rw [getElem?_flatMap_limbs cells i hi]
  have h1 : i / 8 / 2 = i / 16 := by omega
  have h2 : (i / 8) % 2 = 0 ↔ i % 16 < 8 := by omega
  have hc : cells.getD (i / 16) 0 = cells[i / 16]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  simp only [cellLimb, h1, hc]
  by_cases h : i % 16 < 8
  · simp [h2.mpr h, h]
  · simp [show ¬ (i / 8) % 2 = 0 from fun e ↦ h (h2.mp e), h]

/-- **A placed write's limb is the limb the table writes**: when the bytes of the cells at the
value's byte are the output's value and the fills are read off the cells (`placeFills`), each limb
of the cells is `placeLimb`, the fills as `K` words. -/
theorem placedLimb_eq {pc : Fin 8} (S L : KeccakState) (F : K) {written : List E}
    (hlen : written.length = placedCells pc) (hb : placedBytes pc written = outputValue S)
    {fb pb pa fa : UInt64}
    (hf : placeFills (2 * pc.val) (cellLaneList written) = (fb, pb, pa, fa)) {k : ℕ}
    (hk : k < 2 * placedCells pc) :
    (cellLimb written k).lane =
      (placeLimb (outputWordK S) (inputWordK L F (K.ofLane pb) (K.ofLane pa)) (K.ofLane fb)
        (K.ofLane fa) (K.ofLane pa) (2 * pc.val) k).lane := by
  have hll : (cellLaneList written).length = 2 * placedCells pc := by
    rw [cellLaneList_length, hlen]
  obtain ⟨hA, hB, hC, hD⟩ := placeFills_spec pc _ hll hf
  have hk' : k < (cellLaneList written).length := by omega
  have hL := cellLaneList_getElem written hk'
  have hpc := pc.isLt
  have hcell : placedCells pc = (2 * pc.val + 35) / 16 := rfl
  by_cases ha : 8 * k + 8 ≤ 2 * pc.val
  · simp only [placeLimb, ha, ↓reduceIte, K.lane_ofLane]
    rw [← hL, hA k hk' ha]
  by_cases hb' : 2 * pc.val + keccakValueBytes ≤ 8 * k
  · simp only [placeLimb, ha, hb', ↓reduceIte, K.lane_ofLane]
    rw [← hL, ← hB k hk' hb']
  simp only [keccakValueBytes] at hb'
  apply eq_of_bytes
  intro j hj
  have hbyte : ∀ i, 2 * pc.val ≤ 8 * k + j → i = 8 * k + j - 2 * pc.val → i < 20 →
      (outputValue S)[i]? = some (byteOf (cellLimb written k).lane j) := by
    intro i h0 hi hi20
    have h := congrArg (fun l ↦ l[i]?) hb
    simp only [placedBytes, List.getElem?_take, List.getElem?_drop, keccakValueBytes] at h
    simp only [hi20, ↓reduceIte] at h
    rw [show 2 * pc.val + i = 8 * k + j by omega, bytes_getElem? written (by omega),
      show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega] at h
    exact h.symm
  by_cases c1 : 2 * pc.val ≤ 8 * k + j ∧ 8 * k + j < 2 * pc.val + 20
  · rw [byteOf_placeLimb S L F (K.ofLane pb) (K.ofLane pa) (K.ofLane fb) (K.ofLane fa) (by omega)
      hj c1.1 (by simpa [keccakValueBytes] using c1.2),
      List.getD_eq_getElem?_getD, hbyte _ c1.1 rfl (by omega)]
    rfl
  · by_cases c2 : 8 * k + j < 2 * pc.val
    · rw [byteOf_placeLimb_below S L F (K.ofLane pb) (K.ofLane pa) (K.ofLane fb) (K.ofLane fa)
        (by omega) hj (by omega) (by omega) c2, K.lane_ofLane, hC k hk' (by omega) (by omega),
        hL, byteOf_and, byteOf_lowBytes (by omega) hj]
      simp only [show j < 2 * pc.val - 8 * k by omega, ↓reduceIte, UInt8.and_ff']
    · have h3 : 2 * pc.val + 20 ≤ 8 * k + j := by omega
      rw [byteOf_placeLimb_above S L F (K.ofLane pb) (K.ofLane pa) (K.ofLane fb) (K.ofLane fa)
        (by omega) hj (by omega) (by omega) h3, K.lane_ofLane, hD k hk' (by omega) (by omega),
        hL, byteOf_and, byteOf_not_lowBytes (by omega) hj]
      simp only [show ¬ j < 2 * pc.val + 20 - 8 * k by omega, ↓reduceIte, UInt8.and_ff']

/-- **A placed write's cells are the cells a row writes**: the cells a placed write at byte `2·pc`
leaves, holding the output's value there and their other bytes as the fills read off them, are
`writeCell` of the row's output words, input words and fills. -/
theorem writtenCell_eq {f : KeccakFlagBits} {pc : Fin 8} (hp : f.place = some pc)
    (S L : KeccakState) (F : K) {written : List E} (hlen : written.length = placedCells pc)
    (h2 : ∀ x ∈ written, x.limb 2 = 0) (hb : placedBytes pc written = outputValue S)
    {fb pb pa fa : UInt64}
    (hf : placeFills (2 * pc.val) (cellLaneList written) = (fb, pb, pa, fa)) {c : ℕ}
    (hc : c < placedCells pc) :
    written.getD c 0 =
      writeCell f (outputWordK S) (inputWordK L F (K.ofLane pb) (K.ofLane pa)) (K.ofLane fb)
        (K.ofLane fa) (K.ofLane pa) c := by
  have hmem : written.getD c 0 ∈ written := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have e0 : cellLimb written (2 * c) = (written.getD c 0).limb 0 := by
    simp [cellLimb, show 2 * c % 2 = 0 by omega, show 2 * c / 2 = c by omega]
  have e1 : cellLimb written (2 * c + 1) = (written.getD c 0).limb 1 := by
    simp [cellLimb, show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega]
  unfold writeCell
  simp only [hp, hc, ↓reduceIte]
  refine E.ext_limbs ?_ ?_ ?_
  · simp only [limb_ofLimbs, Fin.isValue, Matrix.cons_val_zero, ← e0]
    exact K.ext_lane (placedLimb_eq S L F hlen hb hf (by omega))
  · simp only [limb_ofLimbs, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ← e1]
    exact K.ext_lane (placedLimb_eq S L F hlen hb hf (by omega))
  · rw [h2 _ hmem]
    simp only [limb_ofLimbs, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

end LeanVM.Arithmetization

end
