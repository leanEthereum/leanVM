module

public import ProverAsm.Model.KeccakGkr.Eval.Basic
public import Mathlib.Algebra.CharP.Two

/-!
# Binary polynomials in a ring of characteristic two

`bitsAt n p x` is Layer's `polyAt` in any commutative ring of characteristic two: the binary
polynomial whose coefficients are the low `n` bits of `p`, at `x`. At `x = s` in `E` it is
`polyAt`; at `x = X` in `GF(2)[X]` it is the polynomial itself, which is how `Barrett` reasons
about the carry-less arithmetic of `power.rs`.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (polyAt)

@[expose] public section

variable {R : Type} [CommRing R]

/-- `Σ_{t < n, bit t of p} x^t`. -/
def bitsAt (n p : Nat) (x : R) : R :=
  (List.range n).foldl (fun acc t ↦ if p.testBit t then acc + x ^ t else acc) 0

/-- At the layer point, `bitsAt` is `polyAt`. -/
theorem polyAt_eq_bitsAt (n p : Nat) (s : E) : polyAt n p s = bitsAt n p s := rfl

private theorem foldl_range_ite (n p : Nat) (x y : R) :
    (List.range n).foldl (fun acc t ↦ if p.testBit t then acc + x ^ t else acc) y =
      y + ∑ t ∈ Finset.range n, if p.testBit t then x ^ t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    split <;> simp [add_assoc]

/-- `bitsAt` is a sum. -/
theorem bitsAt_eq_sum (n p : Nat) (x : R) :
    bitsAt n p x = ∑ t ∈ Finset.range n, if p.testBit t then x ^ t else 0 := by
  rw [bitsAt, foldl_range_ite, zero_add]

private theorem ite_xor [CharP R 2] (a b : Bool) (x : R) :
    (if (a ^^ b) = true then x else 0) = (if a = true then x else 0) + (if b = true then x else 0) := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-- A sum (`xor`) of polynomials is the sum of their values. -/
theorem bitsAt_xor [CharP R 2] (n a b : Nat) (x : R) : bitsAt n (a ^^^ b) x = bitsAt n a x + bitsAt n b x := by
  simp only [bitsAt_eq_sum, Nat.testBit_xor, ite_xor, Finset.sum_add_distrib]

/-- The zero polynomial is zero. -/
theorem bitsAt_zero_poly (n : Nat) (x : R) : bitsAt n 0 x = 0 := by
  simp [bitsAt_eq_sum]

/-- The low `k` bits and the rest: `p = (p mod x^k) + x^k·(p / x^k)`. -/
theorem bitsAt_split (k n p : Nat) (x : R) :
    bitsAt (k + n) p x = bitsAt k (p % 2 ^ k) x + x ^ k * bitsAt n (p >>> k) x := by
  simp only [bitsAt_eq_sum, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp ht), Bool.true_and]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.testBit_shiftRight, pow_add]
    split <;> simp

/-- Bits from `n` up add nothing. -/
theorem bitsAt_mod_two_pow (n p : Nat) (x : R) : bitsAt n (p % 2 ^ n) x = bitsAt n p x := by
  simp only [bitsAt_eq_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp ht), Bool.true_and]

/-- Bits from `n` up of a number below `2^n` add nothing. -/
theorem bitsAt_of_lt {n p : Nat} (hp : p < 2 ^ n) (d : Nat) (x : R) :
    bitsAt (n + d) p x = bitsAt n p x := by
  rw [bitsAt_split, Nat.mod_eq_of_lt hp, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hp,
    bitsAt_zero_poly, mul_zero, add_zero]

/-- The constant term and the rest: `p = (p mod 2) + x·(p / 2)`. -/
theorem bitsAt_succ (n p : Nat) (x : R) :
    bitsAt (n + 1) p x = (if p % 2 = 1 then 1 else 0) + x * bitsAt n (p / 2) x := by
  rw [bitsAt_eq_sum, bitsAt_eq_sum, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp [Nat.testBit_zero]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.testBit_succ]
    split <;> simp [pow_succ, mul_comm]

/-- A shift by one is a product by `x`. -/
theorem bitsAt_shiftLeft_one (n p : Nat) (x : R) :
    bitsAt (n + 1) (p <<< 1) x = x * bitsAt n p x := by
  rw [bitsAt_succ, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
  simp

/-- A shift by `k` is a product by `x^k`. -/
theorem bitsAt_shiftLeft (n k p : Nat) (x : R) :
    bitsAt (n + k) (p <<< k) x = x ^ k * bitsAt n p x := by
  induction k generalizing n with
  | zero => rw [Nat.shiftLeft_zero, pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, show p <<< (k + 1) = (p <<< k) <<< 1 by
      rw [Nat.shiftLeft_add], bitsAt_shiftLeft_one, ih, pow_succ', mul_assoc]

/-- A single bit `b < n` is `x^b`. -/
theorem bitsAt_two_pow {n b : Nat} (hb : b < n) (x : R) : bitsAt n (2 ^ b) x = x ^ b := by
  rw [bitsAt_eq_sum]
  simp only [Nat.testBit_two_pow]
  rw [Finset.sum_eq_single b (fun t _ ht ↦ by simp [Ne.symm ht]) (fun h ↦ absurd
    (Finset.mem_range.mpr hb) h)]
  simp

/-- **The carry-less product** of `a < 2^k` by `b < 2^m` is the product, over `k + m` bits. -/
theorem bitsAt_clmul [CharP R 2] (k m : Nat) {a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ m) (x : R) :
    bitsAt (k + m) (clmul k a b) x = bitsAt k a x * bitsAt m b x := by
  induction k generalizing a with
  | zero =>
    rw [clmul, bitsAt_zero_poly, show a = 0 by simpa using ha, bitsAt_zero_poly, zero_mul]
  | succ k ih =>
    rw [clmul, bitsAt_xor, show k + 1 + m = (k + m) + 1 by omega, bitsAt_shiftLeft_one,
      ih (by rw [Nat.pow_succ] at ha; omega), bitsAt_succ k a]
    have hb' : bitsAt (k + m + 1) b x = bitsAt m b x := by
      rw [show k + m + 1 = m + (k + 1) by omega, bitsAt_of_lt hb]
    by_cases h : a % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [hb']
      ring
    · simp only [h, ↓reduceIte]
      rw [bitsAt_zero_poly]
      ring

end

end ProverAsm.Model.KeccakGkr.Power
