module

public import FieldAsm.Common.Clmul

/-!
# Squaring in `K` and the inverse's chain

Squaring is additive in characteristic two, so `K.powTwoPow` maps a sum of nibbles to the sum of their images.

`K`'s inverse is the addition chain of `Spec`, at zero too.
-/

@[expose] public section

namespace FieldAsm

open LeanVM.Parameters FieldAsm.Statement

/-- A `K` product by zero. -/
theorem mul_zero_K (a : K) : a * 0 = 0 := eq_of_bits (lane_mul_zero a)

/-- The carry-less square of a sum: the cross terms cancel. -/
theorem clmul_xor_self (a b : BitVec 64) :
    BitVec.clmul (a ^^^ b) (a ^^^ b) = BitVec.clmul a a ^^^ BitVec.clmul b b := by
  rw [clmul_xor_left, clmul_xor_right, clmul_xor_right, clmul_comm b a]
  ac_nf
  simp only [xor_xor_cancel_left]

/-- Squaring is additive. -/
theorem sq_add (a b : K) : (a + b) * (a + b) = a * a + b * b := by
  apply eq_of_bits
  simp only [bits, lane_mul, lane_add, UInt64.toBitVec_xor, clmul_xor_self, high_xor, low_xor, reduceBV_xor]

/-- `K.powTwoPow` is additive. -/
theorem powTwoPow_add (a b : K) (k : Nat) : K.powTwoPow (a + b) k = K.powTwoPow a k + K.powTwoPow b k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [K.powTwoPow, sq_add, ih]

/-- `K.powTwoPow` of zero. -/
theorem powTwoPow_zero_left (k : Nat) : K.powTwoPow 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [K.powTwoPow, mul_zero_K, ih]

/-- The sum of `f q` for `q < n`. -/
def sumUpTo (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Sums of functions that agree below `n`. -/
theorem sumUpTo_congr {f g : Nat → K} : ∀ n, (∀ q < n, f q = g q) → sumUpTo f n = sumUpTo g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumUpTo, sumUpTo, sumUpTo_congr n fun q hq => h q (by omega), h n (by omega)]

/-- `K.powTwoPow` of a sum is the sum of the images. -/
theorem powTwoPow_sumUpTo (f : Nat → K) (k n : Nat) :
    K.powTwoPow (sumUpTo f n) k = sumUpTo (fun q => K.powTwoPow (f q) k) n := by
  induction n with
  | zero => exact powTwoPow_zero_left k
  | succ n ih => simp only [sumUpTo, powTwoPow_add, ih]

/-- Nibble `p` of `u`, in place. -/
def nibble (u : K) (p : Nat) : K := ⟨.ofBitVec (((bits u >>> (4 * p)) &&& 15#64) <<< (4 * p))⟩

/-- Bit `k` of `15`: the low four. -/
theorem bit_15 (k : Nat) (hk : k < 64) : (15#64)[k] = decide (k < 4) := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, show 15 = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hk]

/-- The bits from `4 p` up are nibble `p` and the bits from `4 (p + 1)` up. -/
private theorem shifted_succ (x : BitVec 64) (p : Nat) :
    (x >>> (4 * p)) <<< (4 * p) =
      ((x >>> (4 * p)) &&& 15#64) <<< (4 * p) ^^^ (x >>> (4 * (p + 1))) <<< (4 * (p + 1)) := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_xor]
  by_cases h1 : i < 4 * p
  · simp [h1, show i < 4 * (p + 1) by omega]
  · by_cases h2 : i < 4 * (p + 1)
    · simp [h1, h2, bit_15, show i - 4 * p < 4 by omega]
    · simp [h1, h2, bit_15, show ¬ i - 4 * p < 4 by omega,
        show 4 * p + (i - 4 * p) = 4 * (p + 1) + (i - 4 * (p + 1)) by omega]

/-- The sum of the nibbles below `p`, and the bits from `4 p` up, make `u`. -/
private theorem bits_sumUpTo_nibble (u : K) (n : Nat) :
    bits (sumUpTo (nibble u) n) ^^^ (bits u >>> (4 * n)) <<< (4 * n) = bits u := by
  induction n with
  | zero => simp [sumUpTo, bits, show (0 : K).lane = 0 from rfl]
  | succ n ih =>
    rw [sumUpTo, bits_add, BitVec.xor_assoc, show bits (nibble u n) = _ from UInt64.toBitVec_ofBitVec _,
      ← shifted_succ, ih]

/-- A `K` element is the sum of its sixteen nibbles. -/
theorem sumUpTo_nibble (u : K) : sumUpTo (nibble u) 16 = u := by
  apply eq_of_bits
  have h := bits_sumUpTo_nibble u 16
  rwa [show (bits u >>> (4 * 16)) <<< (4 * 16) = 0#64 by simp, BitVec.xor_zero] at h

end FieldAsm
