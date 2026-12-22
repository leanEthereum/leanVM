module

public import Spec.Keccak

/-!
# Words of bytes

The Rust reads a lane from bytes with `u64::from_le_bytes` and writes one with `to_le_bytes`. Here
the word of eight bytes is `laneOf` (the specification's `littleEndianLane` reads lane `i` of a byte
string as `laneOf` of its bytes from `8i`, `littleEndianLane_eq`), and the bytes of a word are the
specification's `wordBytes`. A lane's bit `t` is bit `t % 8` of byte `t / 8` (`testBit_laneOf`), so
`laneOf` takes a bytewise XOR to the XOR of the words (`laneOf_xor`) and one byte to a shifted word
(`laneOf_single`). `lane_padBlock` reads the padded last block's lane `j` as the Rust builds it:
the remaining bytes' word, `PAD_FIRST` shifted to the first free byte, and `PAD_LAST` in lane `16`.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- The little-endian word of the eight bytes `f 0, …, f 7`: `u64::from_le_bytes`. -/
def laneOf (f : Nat → UInt8) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((f k).toUInt64 <<< (8 * k).toUInt64)) 0

theorem littleEndianLane_eq (bytes : List UInt8) (i : Nat) :
    littleEndianLane bytes i = laneOf fun k ↦ bytes.getD (8 * i + k) 0 := (rfl)

theorem testBit_byte (b : UInt8) {j : Nat} (hj : 8 ≤ j) : b.toNat.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) hj))

private theorem testBit_laneOf_aux (f : Nat → UInt8) (m : Nat) (hm : m ≤ 8) (t : Nat) :
    ((List.range m).foldl (fun acc k ↦ acc ||| ((f k).toUInt64 <<< (8 * k).toUInt64))
      0).toNat.testBit t = (decide (t < 8 * m) && (f (t / 8)).toNat.testBit (t % 8)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toNat_or,
      Nat.testBit_or, ih (by omega), UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, UInt8.toNat_toUInt64]
    have h8 : (8 * m).toUInt64.toNat % 64 = 8 * m := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      omega
    rw [h8]
    by_cases h1 : t < 8 * m
    · simp [h1, show t < 8 * (m + 1) by omega, show ¬ 8 * m ≤ t by omega]
    · by_cases h2 : t < 8 * m + 8
      · have hq : t / 8 = m := by omega
        have hr : t % 8 = t - 8 * m := by omega
        simp [h1, show t < 8 * (m + 1) by omega, show 8 * m ≤ t by omega,
          show t < 64 by omega, hq, hr]
      · simp [h1, show ¬ t < 8 * (m + 1) by omega, testBit_byte _ (show 8 ≤ t - 8 * m by omega)]

/-- **A lane's bit `t` is bit `t % 8` of byte `t / 8`.** -/
theorem testBit_laneOf (f : Nat → UInt8) (t : Nat) :
    (laneOf f).toNat.testBit t = (decide (t < 64) && (f (t / 8)).toNat.testBit (t % 8)) :=
  testBit_laneOf_aux f 8 (Nat.le_refl 8) t

theorem eq_of_testBit {a b : UInt64} (h : ∀ t < 64, a.toNat.testBit t = b.toNat.testBit t) :
    a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 64
  · exact h t ht
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega)
      (by omega))), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem laneOf_congr {f g : Nat → UInt8} (h : ∀ k < 8, f k = g k) : laneOf f = laneOf g :=
  eq_of_testBit fun t ht ↦ by
    rw [testBit_laneOf, testBit_laneOf, h _ (by omega)]

theorem laneOf_xor (f g : Nat → UInt8) :
    laneOf (fun k ↦ f k ^^^ g k) = laneOf f ^^^ laneOf g :=
  eq_of_testBit fun t ht ↦ by
    rw [UInt64.toNat_xor, Nat.testBit_xor, testBit_laneOf, testBit_laneOf, testBit_laneOf,
      UInt8.toNat_xor, Nat.testBit_xor]
    simp [ht]

theorem laneOf_zero : laneOf (fun _ ↦ 0) = 0 :=
  eq_of_testBit fun t ht ↦ by simp [testBit_laneOf]

/-- The word of one byte `b` at position `c`. -/
theorem laneOf_single (b : UInt8) {c : Nat} (hc : c < 8) :
    laneOf (fun k ↦ if k = c then b else 0) = b.toUInt64 <<< (8 * c).toUInt64 :=
  eq_of_testBit fun t ht ↦ by
    have h8 : (8 * c).toUInt64.toNat % 64 = 8 * c := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      omega
    rw [testBit_laneOf, UInt64.toNat_shiftLeft, h8, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      UInt8.toNat_toUInt64]
    by_cases hq : t / 8 = c
    · simp [ht, hq, show 8 * c ≤ t by omega, show t % 8 = t - 8 * c by omega]
    · by_cases hlt : t < 8 * c
      · simp [hq, show ¬ 8 * c ≤ t by omega]
      · simp [hq, ht, testBit_byte _ (show 8 ≤ t - 8 * c by omega)]

theorem getD_take (l : List UInt8) (n p : Nat) :
    (l.take n).getD p 0 = if p < n then l.getD p 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem getD_drop (l : List UInt8) (n p : Nat) : (l.drop n).getD p 0 = l.getD (n + p) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_of_length_le (l : List UInt8) {p : Nat} (hp : l.length ≤ p) : l.getD p 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]

/-- The padded block's bytes: the remaining bytes, `padFirst` after them, `padLast` last. -/
theorem getD_padBlock (rem : List UInt8) (hr : rem.length < 136) {p : Nat} (hp : p < 136) :
    (padBlock rem).getD p 0 = rem.getD p 0 ^^^ (if p = rem.length then 1 else 0) ^^^
      (if p = 135 then 0x80 else 0) := by
  simp only [padBlock, rate, padFirst, padLast, List.getD_eq_getElem?_getD, List.getElem?_modify,
    List.getElem?_append, List.getElem?_replicate]
  by_cases h1 : p < rem.length
  · simp [h1, show ¬ rem.length = p by omega, show ¬ p = rem.length by omega,
      show ¬ 135 = p by omega, show ¬ p = 135 by omega]
  · simp only [h1, ↓reduceIte, show p - rem.length < 136 - rem.length by omega,
      List.getElem?_eq_none (show rem.length ≤ p by omega)]
    by_cases h2 : p = 135
    · subst h2
      by_cases h3 : rem.length = 135
      · simp [h3]
      · simp [h3, Ne.symm h3]
    · by_cases h3 : p = rem.length
      · subst h3; simp [h2, Ne.symm h2]
      · simp [h2, h3, Ne.symm h2, Ne.symm h3]

/-- `PAD_FIRST` shifted to byte `c` of its word: `u64::from(PAD_FIRST) << (8 * c)`. -/
def padFirstAt (c : Nat) : UInt64 := padFirst.toUInt64 <<< (8 * c).toUInt64

/-- `END_BIT`: `PAD_LAST` as it sits in lane `16`, the rate's last. -/
def endBit : UInt64 := padLast.toUInt64 <<< 56

/-- **Lane `j` of the padded last block**: the word of the remaining bytes from `8j`, XOR
`PAD_FIRST` in the lane of the first free byte, XOR `END_BIT` in lane `16`. -/
theorem lane_padBlock (rem : List UInt8) (hr : rem.length < 136) {j : Nat} (hj : j < 17) :
    littleEndianLane (padBlock rem) j =
      (laneOf fun k ↦ rem.getD (8 * j + k) 0) ^^^
        (if j = rem.length / 8 then padFirstAt (rem.length % 8) else 0) ^^^
        (if j = 16 then endBit else 0) := by
  rw [littleEndianLane_eq, laneOf_congr (g := fun k ↦ rem.getD (8 * j + k) 0 ^^^
      (if 8 * j + k = rem.length then 1 else 0) ^^^ (if 8 * j + k = 135 then 0x80 else 0))
    fun k _ ↦ getD_padBlock rem hr (by omega), laneOf_xor, laneOf_xor]
  congr 2
  · by_cases h : j = rem.length / 8
    · rw [ite_eq_left h, laneOf_congr (g := fun k ↦ if k = rem.length % 8 then 1 else 0) fun k _ ↦ by
          simp only [show 8 * j + k = rem.length ↔ k = rem.length % 8 from
            ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩],
        laneOf_single _ (by omega)]
      rfl
    · rw [ite_eq_right h, laneOf_congr (g := fun _ ↦ 0) fun k _ ↦ ite_eq_right (by omega), laneOf_zero]
  · by_cases h : j = 16
    · rw [ite_eq_left h, laneOf_congr (g := fun k ↦ if k = 7 then 0x80 else 0) fun k _ ↦ by
          simp only [show 8 * j + k = 135 ↔ k = 7 from ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩],
        laneOf_single _ (by omega)]
      rfl
    · rw [ite_eq_right h, laneOf_congr (g := fun _ ↦ 0) fun k _ ↦ ite_eq_right (by omega), laneOf_zero]

end ProverAsm.Model.Keccak.Sponge

end
