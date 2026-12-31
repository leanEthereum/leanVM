/-
  LeanVM.Semantics.KeccakBytes

  A 64-bit word as its eight bytes: the bytes of the bitwise operations, of shifts by whole bytes
  and of a lane read from bytes, so that identities of words are checked byte by byte.
-/

module

public import Spec.LeanIsa
import Common.Lanes
import LeanVM.Protocol.KeccakHash
import Mathlib.Tactic.IntervalCases

/-!
# Words as bytes

`byteOf w k` is byte `k` of `w`, little endian (`wordBytes`). Two words are equal when their eight
bytes are (`eq_of_bytes`), and the bytes of `^^^`, `&&&`, `|||`, of a shift by whole bytes and of
`littleEndianLane` are those of the operands (`byteOf_xor`, …, `byteOf_littleEndianLane`). The
`KECCAK` row's words (`Spec/Verifier/Layout.lean`) are byte windows, so their identities
reduce to identities of bytes.
-/

namespace LeanVM.Semantics

open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Byte `k` of a word, little endian. -/
def byteOf (w : UInt64) (k : ℕ) : UInt8 := (w >>> (8 * k).toUInt64).toUInt8

theorem wordBytes_eq_map (w : UInt64) : wordBytes w = (List.range 8).map (byteOf w) := rfl

/-- **Two words with the same eight bytes are equal.** -/
theorem eq_of_bytes {a b : UInt64} (h : ∀ k < 8, byteOf a k = byteOf b k) : a = b :=
  wordBytes_injective (by
    rw [wordBytes_eq_map, wordBytes_eq_map]
    exact List.map_congr_left fun k hk ↦ h k (List.mem_range.mp hk))

@[simp] theorem byteOf_xor (a b : UInt64) (k : ℕ) :
    byteOf (a ^^^ b) k = byteOf a k ^^^ byteOf b k := by
  simp [byteOf, UInt64.shiftRight_xor, UInt64.toUInt8_xor]

@[simp] theorem byteOf_and (a b : UInt64) (k : ℕ) :
    byteOf (a &&& b) k = byteOf a k &&& byteOf b k := by
  simp [byteOf, UInt64.shiftRight_and, UInt64.toUInt8_and]

@[simp] theorem byteOf_or (a b : UInt64) (k : ℕ) :
    byteOf (a ||| b) k = byteOf a k ||| byteOf b k := by
  simp [byteOf, UInt64.shiftRight_or, UInt64.toUInt8_or]

@[simp] theorem byteOf_zero (k : ℕ) : byteOf 0 k = 0 := by
  simp [byteOf]

theorem byteOf_toNat (w : UInt64) (k : ℕ) (hk : k < 8) :
    (byteOf w k).toNat = w.toNat / 2 ^ (8 * k) % 256 := by
  unfold byteOf
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  rw [this, Nat.shiftRight_eq_div_pow]

/-- The bytes of a left shift by `j` bytes. -/
theorem byteOf_shiftLeft (w : UInt64) {j k : ℕ} (hj : j < 8) (hk : k < 8) :
    byteOf (w <<< (8 * j).toUInt64) k = if j ≤ k then byteOf w (k - j) else 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_shiftLeft]
  have : (8 * j).toUInt64.toNat % 64 = 8 * j := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  rw [this, Nat.shiftLeft_eq]
  have hw := w.toNat_lt
  split_ifs with h
  · rw [byteOf_toNat _ _ (by omega)]
    interval_cases j <;> interval_cases k <;> omega
  · show _ = 0
    interval_cases j <;> interval_cases k <;> omega

/-- The bytes of a right shift by `j` bytes. -/
theorem byteOf_shiftRight (w : UInt64) {j k : ℕ} (hj : j < 8) (hk : k < 8) :
    byteOf (w >>> (8 * j).toUInt64) k = if k + j < 8 then byteOf w (k + j) else 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_shiftRight]
  have : (8 * j).toUInt64.toNat % 64 = 8 * j := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  rw [this, Nat.shiftRight_eq_div_pow]
  have hw := w.toNat_lt
  split_ifs with h
  · rw [byteOf_toNat _ _ (by omega)]
    interval_cases j <;> interval_cases k <;> omega
  · show _ = 0
    interval_cases j <;> interval_cases k <;> omega

/-- The bytes of a shift left by a literal amount, a whole number of bytes. -/
theorem byteOf_shiftLeft' (w s : UInt64) {k : ℕ} (hs : s.toNat % 8 = 0) (hs' : s.toNat < 64)
    (hk : k < 8) :
    byteOf (w <<< s) k = if s.toNat / 8 ≤ k then byteOf w (k - s.toNat / 8) else 0 := by
  have e : s = (8 * (s.toNat / 8)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  conv_lhs => rw [e]
  exact byteOf_shiftLeft w (by omega) hk

/-- The bytes of a shift right by a literal amount, a whole number of bytes. -/
theorem byteOf_shiftRight' (w s : UInt64) {k : ℕ} (hs : s.toNat % 8 = 0) (hs' : s.toNat < 64)
    (hk : k < 8) :
    byteOf (w >>> s) k = if k + s.toNat / 8 < 8 then byteOf w (k + s.toNat / 8) else 0 := by
  have e : s = (8 * (s.toNat / 8)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  conv_lhs => rw [e]
  exact byteOf_shiftRight w (by omega) hk

/-- The bytes of a lane read from bytes. -/
theorem byteOf_littleEndianLane (bs : List UInt8) {k : ℕ} (hk : k < 8) :
    byteOf (littleEndianLane bs 0) k = bs.getD k 0 := by
  have h := congrArg (·.getD k 0) (LeanVM.RpmVcv.wordBytes_leLane bs 0)
  simp only [wordBytes_eq_map] at h
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
    at h
  simpa using h

/-- The bytes of lane `l` read from bytes. -/
theorem byteOf_littleEndianLane_at (bs : List UInt8) (l : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (littleEndianLane bs l) k = bs.getD (8 * l + k) 0 := by
  have h := LeanVM.RpmVcv.wordBytes_leLane_getD bs l k hk
  rwa [wordBytes_eq_map, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range] at h

/-- The bytes of a limb that holds `[a, b)` of `bytes`: byte `a + k` below `b`, zero from there. -/
theorem byteOf_limbOfBytes (bytes : List UInt8) (a b : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (limbOfBytes bytes a b).lane k = if a + k < b then bytes.getD (a + k) 0 else 0 := by
  show byteOf (littleEndianLane _ 0) k = _
  rw [byteOf_littleEndianLane _ hk, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take, List.getD_eq_getElem?_getD]
  split_ifs <;> rfl

/-- The bytes of a state are its lanes'. -/
theorem getD_stateBytes (S : KeccakState) {i : ℕ} (hi : i < 200) :
    (stateBytes S).getD i 0 = byteOf (Keccak.lane S (i / 8)) (i % 8) := by
  have h : stateBytes S = LeanVM.RpmVcv.lanesBytes ((List.range 25).map (Keccak.lane S)) := by
    rw [stateBytes, LeanVM.RpmVcv.lanesBytes, List.flatMap_map]
  rw [h, LeanVM.RpmVcv.getD_lanesBytes _ _ (by simpa using hi), wordBytes_eq_map,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-- The bytes of a mask of the low `n` bytes. -/
theorem byteOf_lowMask {n k : ℕ} (hn : n < 8) (hk : k < 8) :
    byteOf (((1 : UInt64) <<< (8 * n).toUInt64) - 1) k = if k < n then 255 else 0 := by
  interval_cases n <;> interval_cases k <;> decide

/-- The bytes of a literal word, evaluated. -/
@[simp] theorem byteOf_ofNat (n : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (no_index (OfNat.ofNat n : UInt64)) k = UInt8.ofNat (n % 2 ^ 64 / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  simp [UInt64.toNat_ofNat]

@[simp] theorem UInt8.and_ff (x : UInt8) : x &&& 255 = x := by revert x; decide

theorem UInt8.xor_left_comm' (a b c : UInt8) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt8.xor_assoc, UInt8.xor_comm a b, UInt8.xor_assoc]

theorem UInt8.xor_cancel_left (a b : UInt8) : a ^^^ (a ^^^ b) = b := by
  rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]

/-- A `K` sum's lane is the lanes' `XOR`. -/
@[simp] theorem K.lane_add (a b : LeanVM.Parameters.K) : (a + b).lane = a.lane ^^^ b.lane := rfl

@[simp] theorem K.lane_zero : (0 : LeanVM.Parameters.K).lane = 0 := rfl

/-- `natCast` amounts of a shift, as literals. -/
@[simp] theorem Nat.toUInt64_ofNat' (n : ℕ) :
    (no_index (OfNat.ofNat n : ℕ)).toUInt64 = (OfNat.ofNat n : UInt64) := rfl

end

end LeanVM.Semantics
