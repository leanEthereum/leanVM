/-
  LeanVM.Guest.B1.Sig.XmssHonestCells

  The cells an honest prover hints for bytes, and what they hold: a value's two cells (`bytesCells`),
  a number's cell (`lowBytesWord`), a cell of sixteen bytes (`cellOfBytes`).
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.Bytes
public import Statement.LeanVmGuestProver
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Honest cells

A value of `20` bytes is hinted as its slot's two cells (`bytesCells`): its first sixteen bytes as
a cell, its last four bytes in the low limb of a second cell. The slot holds the value
(`bytesCells_slot`), its second cell is canonical (`bytesCells_tail`) and every cell has a zero
top limb.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- A byte list read to `n` bytes, missing ones zero. -/
def padN (c : List UInt8) (n : ℕ) : List UInt8 := (List.range n).map fun k ↦ c.getD k 0

theorem length_padN (c : List UInt8) (n : ℕ) : (padN c n).length = n := by simp [padN]

theorem padN_of_length {c : List UInt8} {n : ℕ} (h : c.length = n) : padN c n = c := by
  subst h
  refine List.ext_getElem (by simp [padN]) fun i h1 h2 ↦ ?_
  simp only [padN, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- The bytes of a word read from bytes. -/
theorem wordBytes_leLane0 (c : List UInt8) : wordBytes (littleEndianLane c 0) = padN c 8 := by
  rw [wordBytes_eq_map]
  refine List.map_congr_left fun k hk ↦ ?_
  rw [byteOf_lane c 0 (List.mem_range.mp hk), Nat.mul_zero, Nat.zero_add]

theorem padN_eq_take {c : List UInt8} {n : ℕ} (h : n ≤ c.length) : padN c n = c.take n := by
  refine List.ext_getElem (by simp [padN]; omega) fun i h1 h2 ↦ ?_
  simp only [padN, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by simp [padN] at h1; omega)]

theorem padN_add (c : List UInt8) (a b : ℕ) : padN c (a + b) = padN c a ++ padN (c.drop a) b := by
  simp only [padN, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem padN_nil (n : ℕ) : padN [] n = List.replicate n 0 := by
  refine List.ext_getElem (by simp [padN]) fun i h1 h2 ↦ ?_
  simp [padN]

/-- **A cell of bytes**: its sixteen bytes, missing ones zero. -/
theorem cellBytes_cellOfBytes (c : List UInt8) : cellBytes (cellOfBytes c) = padN c 16 := by
  simp only [cellBytes, cellOfBytes, ofLimbs_limb0, ofLimbs_limb1, K.toBytes, lane_ofLane]
  rw [show (1 : ℕ) = 0 + 1 from rfl, leLane_succ, wordBytes_leLane0, wordBytes_leLane0,
    show (16 : ℕ) = 8 + 8 from rfl, padN_add]

theorem cellBytes_lowBytesWord (c : List UInt8) :
    cellBytes (lowBytesWord c) = padN c 8 ++ List.replicate 8 0 := by
  show wordBytes (littleEndianLane c 0) ++ wordBytes 0 = _
  rw [wordBytes_leLane0]
  congr 1

theorem cellOfBytes_limb2 (c : List UInt8) : (cellOfBytes c).limb 2 = 0 := rfl

theorem lowBytesWord_limb2 (c : List UInt8) : (lowBytesWord c).limb 2 = 0 := rfl

/-! ## A value's two cells -/

theorem bytesCells_getD_zero (v : List UInt8) : (bytesCells v).getD 0 0 = cellOfBytes (v.take 16) := rfl

theorem bytesCells_getD_one (v : List UInt8) :
    (bytesCells v).getD 1 0 = lowBytesWord ((v.drop 16).take 4) := rfl

theorem bytesCells_limb2' (v : List UInt8) (j : ℕ) : ((bytesCells v).getD j 0).limb 2 = 0 := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · simp [bytesCells, List.getD_eq_getElem?_getD, limb_zero]

theorem take_append_take_drop (v : List UInt8) (a b : ℕ) :
    v.take a ++ (v.drop a).take b = v.take (a + b) := by
  rw [List.take_add]

/-- **A value's cells hold it** at byte `0`. -/
theorem placedBytes_bytesCells {v : List UInt8} (hv : v.length = 20) :
    placedBytes 0 (bytesCells v) = v := by
  rw [placedBytes_cellBytes]
  simp only [bytesCells, cellsBytes_cons, cellsBytes_nil, List.append_nil, cellBytes_cellOfBytes,
    cellBytes_lowBytesWord]
  have h4 : (v.drop 16).take 4 = v.drop 16 := List.take_of_length_le (by simp [hv])
  have hp : padN ((v.drop 16).take 4) 8 = v.drop 16 ++ List.replicate 4 0 := by
    rw [h4, show (8 : ℕ) = 4 + 4 from rfl, padN_add, padN_of_length (by simp [hv]),
      List.drop_eq_nil_of_le (as := v.drop 16) (i := 4) (by simp [hv]), padN_nil]
  rw [padN_of_length (c := v.take 16) (by simp [hv]), hp]
  simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, keccakValueBytes, List.append_assoc]
  rw [← List.append_assoc (v.take 16), List.take_append_drop]
  exact List.take_left' hv

/-! ## Lanes -/

theorem leLane_shr_zero (c : List UInt8) {j : ℕ} (hj : j < 8) (hc : c.length ≤ j) :
    littleEndianLane c 0 >>> (8 * j).toUInt64 = 0 := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_shiftRight _ hj hk, byteOf_zero]
  split
  · rw [byteOf_lane c 0 (by omega), Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl
  · rfl

theorem leLane_shr32 {c : List UInt8} (hc : c.length ≤ 4) : littleEndianLane c 0 >>> 32 = 0 :=
  leLane_shr_zero c (j := 4) (by norm_num) hc

theorem leLane_shr16 {c : List UInt8} (hc : c.length ≤ 2) : littleEndianLane c 0 >>> 16 = 0 :=
  leLane_shr_zero c (j := 2) (by norm_num) hc

theorem slotTail_lowBytesWord {c : List UInt8} (hc : c.length ≤ 4) : SlotTail (lowBytesWord c) :=
  ⟨leLane_shr32 hc, rfl⟩

theorem slotTail_bytesCells (v : List UInt8) : SlotTail ((bytesCells v).getD 1 0) :=
  slotTail_lowBytesWord (by simp)

theorem leNat_replicate_zero (m : ℕ) : leNat (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show (0 : UInt8).toNat + 256 * leNat (List.replicate m 0) = 0
    rw [ih]
    rfl

/-- The number of a short word: its lane's. -/
def lowNum (c : List UInt8) : ℕ := kToNat (K.ofLane (littleEndianLane c 0))

/-- **A short word is a number**: the word of at most eight bytes is the word of the number whose
little-endian bytes they are. -/
theorem lowBytesWord_eq {c : List UInt8} (hc : c.length ≤ 8) :
    lowBytesWord c = word (lowNum c) 0 ∧ lowNum c < 256 ^ c.length ∧ leBytes (lowNum c) c.length = c := by
  set k : K := K.ofLane (littleEndianLane c 0) with hk
  have hn : lowNum c = kToNat k := rfl
  rw [hn]
  set n := kToNat k with hn'
  have hb : leBytes n 8 = padN c 8 := by
    rw [← kBytes_eq]
    exact wordBytes_leLane0 c
  have hpad : padN c 8 = c ++ List.replicate (8 - c.length) 0 := by
    conv_lhs => rw [show (8 : ℕ) = c.length + (8 - c.length) by omega]
    rw [padN_add, padN_of_length rfl, List.drop_eq_nil_of_le (le_refl _), padN_nil]
  have happ := leBytes_append n c.length (8 - c.length)
  rw [show c.length + (8 - c.length) = 8 by omega, hb, hpad] at happ
  obtain ⟨h1, h2⟩ := List.append_inj happ (by simp)
  refine ⟨?_, ?_, h1⟩
  · show ofK k = ofK (K.ofBits (kToNat k))
    rw [ofBits_kToNat]
  · have hlt : n / 256 ^ c.length < 256 ^ (8 - c.length) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 8 - c.length + c.length = 8 by omega]
      have := kToNat_lt k
      norm_num
      omega
    have h0 := leNat_leBytes (n / 256 ^ c.length) (8 - c.length)
    rw [h2, leNat_replicate_zero, Nat.mod_eq_of_lt hlt] at h0
    have := (Nat.div_eq_zero_iff.mp h0.symm)
    rcases this with h | h
    · exact absurd h (by positivity)
    · exact h

/-! ## Chunks -/

/-- A list's first `k n` bytes are its `n` chunks of `k` bytes. -/
theorem take_eq_flatMap_chunks (bs : List UInt8) (k n : ℕ) :
    bs.take (k * n) = (List.range n).flatMap fun i ↦ (bs.drop (k * i)).take k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      Nat.mul_succ k n, List.take_add]

end
end LeanVM.Guest.B1.Sig
