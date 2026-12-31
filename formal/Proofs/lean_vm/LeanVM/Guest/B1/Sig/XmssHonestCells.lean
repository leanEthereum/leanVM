/-
  LeanVM.Guest.B1.Sig.XmssHonestCells

  The words an honest prover hints for bytes, and what they hold: a number's word (`lowBytesWord`), a
  cell of sixteen bytes (`cellOfBytes`), an index's part of an address word (`indexWord`).
-/

module

public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.Bytes
public import Spec.Guest.Prover
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Honest words

A run of at most eight bytes is hinted as a word of `K`, the word of the number whose little-endian
bytes they are (`lowBytesWord_eq`); sixteen bytes as a cell (`cellBytes_cellOfBytes`). `BE_32(v)` where
word `2` holds an address's `w3` is the guest's constant `adrs_words(0, v)` (`indexWord_eq`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest
open LeanVM.Guest.Prover hiding valueWord
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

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

theorem cellOfBytes_limb2 (c : List UInt8) : (cellOfBytes c).limb 2 = 0 := rfl

/-! ## Words of `K` -/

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

/-- **`indexWord v` is the address word `adrs_words(0, v)`.** -/
theorem indexWord_eq (v : ℕ) : indexWord v = wordN (adrsW 0 v) := by
  have h0 : ∀ c : List UInt8, E.toBytes (lowBytesWord c) = wordBytes (littleEndianLane c 0) ++ List.replicate 16 0 :=
    fun c ↦ by
      show wordBytes _ ++ wordBytes 0 ++ wordBytes 0 = _
      rw [List.append_assoc]
      rfl
  refine WordHolds.ext (n := 8) ?_ (adrsW_holds (by norm_num) v) ?_
  · rw [WordHolds, indexWord, h0, List.drop_left' (by simp)]
  · rw [adrsW_bytes (by norm_num), firstBytes, indexWord, h0, List.take_left' (by simp), wordBytes_leLane0,
      padN_of_length (by simp [HashSig.bigEndian])]
    rfl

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
