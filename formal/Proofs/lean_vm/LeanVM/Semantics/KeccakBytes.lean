/-
  LeanVM.Semantics.KeccakBytes

  A 64-bit word as its eight bytes: the bytes of the bitwise operations, of shifts by whole bytes
  and of a lane read from bytes, so that identities of words are checked byte by byte.
-/

module

public import LeanVM.Facts.KeccakWords
import Common.Lanes
import LeanVM.Protocol.KeccakHash
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Words as bytes

`byteOf w k` is byte `k` of `w`, little endian (`wordBytes`). Two words are equal when their eight
bytes are (`eq_of_bytes`), and the bytes of `^^^`, `&&&`, `|||`, of a shift by whole bytes and of
`littleEndianLane` are those of the operands (`byteOf_xor`, …, `byteOf_littleEndianLane`). A word that holds a run of bytes
(`wordOfBytes`) is read limb by limb (`limb_wordOfBytes`) or byte by byte (`getD_toBytes_wordOfBytes`). The
`KECCAK` row's words (`Spec/Verifier/Layout.lean`) are byte windows, so their identities
reduce to identities of bytes.
-/

namespace LeanVM.Semantics

open LeanVM.Protocol.KeccakHash
open LeanVM.Parameters (ofLimbs_limb)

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

/-- The limb that holds `[a, b)` of `bytes`, at most eight bytes, from its byte `0` on, zero beyond. -/
def runLimb (bytes : List UInt8) (a b : ℕ) : LeanVM.Parameters.K :=
  LeanVM.Parameters.K.ofLane (littleEndianLane ((bytes.take b).drop a) 0)

/-- The bytes of a limb that holds `[a, b)` of `bytes`: byte `a + k` below `b`, zero from there. -/
theorem byteOf_runLimb (bytes : List UInt8) (a b : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (runLimb bytes a b).lane k = if a + k < b then bytes.getD (a + k) 0 else 0 := by
  show byteOf (littleEndianLane _ 0) k = _
  rw [byteOf_littleEndianLane _ hk, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take, List.getD_eq_getElem?_getD]
  split_ifs <;> rfl

/-- Limb `i` of the word that holds `[a, b)` of `bytes` holds them from byte `a + 8i` on. -/
theorem limb_wordOfBytes (bytes : List UInt8) (a b : ℕ) (i : Fin 3) :
    (wordOfBytes bytes a b).limb i = runLimb bytes (a + 8 * i) b := by
  have h : (wordOfBytes bytes a b).limb i =
      LeanVM.Parameters.K.ofLane (littleEndianLane ((bytes.take b).drop a) i) := by
    fin_cases i <;> rfl
  rw [h, runLimb]
  congr 1
  refine eq_of_bytes fun k hk ↦ ?_
  rw [byteOf_littleEndianLane_at _ _ hk, byteOf_littleEndianLane _ hk]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- Byte `j` of a word is byte `j % 8` of its limb `j / 8`. -/
theorem getD_toBytes (x : LeanVM.Parameters.E) (i : Fin 3) {k : ℕ} (hk : k < 8) :
    x.toBytes.getD (8 * i + k) 0 = byteOf (x.limb i).lane k := by
  fin_cases i <;> interval_cases k <;> rfl

theorem length_toBytes (x : LeanVM.Parameters.E) : x.toBytes.length = 24 := rfl

/-- **A word that holds `[a, b)` of `bytes`, byte by byte**: byte `a + j` below `b`, zero from
there. -/
theorem getD_toBytes_wordOfBytes (bytes : List UInt8) (a b : ℕ) {j : ℕ} (hj : j < 24) :
    (wordOfBytes bytes a b).toBytes.getD j 0 = if a + j < b then bytes.getD (a + j) 0 else 0 := by
  have h := getD_toBytes (wordOfBytes bytes a b) ⟨j / 8, by omega⟩ (k := j % 8) (by omega)
  rw [limb_wordOfBytes, byteOf_runLimb _ _ _ (by omega)] at h
  simpa only [Nat.div_add_mod, Nat.add_assoc] using h

/-- **Two words with the same bytes are equal.** -/
theorem E.eq_of_bytes {x y : LeanVM.Parameters.E}
    (h : ∀ j < 24, x.toBytes.getD j 0 = y.toBytes.getD j 0) : x = y := by
  have hl : ∀ i : Fin 3, x.limb i = y.limb i := fun i ↦ by
    have hb := LeanVM.Semantics.eq_of_bytes (a := (x.limb i).lane) (b := (y.limb i).lane)
      fun k hk ↦ by rw [← getD_toBytes x i hk, ← getD_toBytes y i hk, h _ (by omega)]
    have ha : LeanVM.Parameters.K.ofLane (x.limb i).lane = LeanVM.Parameters.K.ofLane (y.limb i).lane :=
      congrArg _ hb
    exact ha
  rw [← ofLimbs_limb x, ← ofLimbs_limb y, hl 0, hl 1, hl 2]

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
