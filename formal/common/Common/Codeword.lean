module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting digit words by their sum

`codeCount k n s`, the number of words of `n` digits below `k` whose digits sum to `s`, is the
coefficient of `z^s` in `(1 + z + ⋯ + z^(k-1))^n`, the count of the target-sum codewords. Packing
the polynomial into one natural number in base `2^129`, above every coefficient when `k^n < 2^129`,
turns the product of the `n` factors into a `Nat` power and the coefficient into one of its digits
(`codeCount_eq_digit`), so the kernel evaluates the count as arithmetic on one numeral. The base-`B`
digits of a number (`digit_of_sum`, `sum_digits_eq`, `sum_digits_lt`) also pack a codeword into its
digest.
-/

open Finset

namespace Common.Codeword

/-- A base above every coefficient, so the coefficients are the digits. -/
def base : Nat := 2 ^ 129

/-- Digit `k` of a number written with base-`B` digits `c`. -/
theorem digit_of_sum (B : Nat) (hB : 0 < B) (c : Nat → Nat) (hc : ∀ s, c s < B) :
    ∀ (n k : Nat), k < n → (∑ s ∈ range n, c s * B ^ s) / B ^ k % B = c k := by
  intro n
  induction n generalizing c with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      have hsplit : ∑ s ∈ range (n + 1), c s * B ^ s
          = c 0 + B * ∑ s ∈ range n, c (s + 1) * B ^ s := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one, pow_succ]
        rw [Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      cases k with
      | zero =>
          rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hc 0)]
      | succ k =>
          rw [hsplit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
            Nat.div_eq_of_lt (hc 0), Nat.zero_add]
          exact ih (fun s => c (s + 1)) (fun s => hc (s + 1)) k (Nat.lt_of_succ_lt_succ hk)

/-- A number below `B^k` is the sum of its `k` base-`B` digits. -/
theorem sum_digits_eq (B : Nat) (hB : 0 < B) :
    ∀ (k n : Nat), n < B ^ k → ∑ j ∈ range k, (n / B ^ j % B) * B ^ j = n := by
  intro k
  induction k with
  | zero => intro n hn; simp at hn; simp [hn]
  | succ k ih =>
      intro n hn
      rw [Finset.sum_range_succ']
      have hdiv : n / B < B ^ k := by
        rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at hn
      have hrest : ∑ j ∈ range k, (n / B ^ (j + 1) % B) * B ^ (j + 1) = B * (n / B) := by
        rw [← ih (n / B) hdiv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (B ^ j) B,
          ← Nat.div_div_eq_div_mul]
        ring
      rw [hrest]
      simp only [pow_zero, Nat.div_one, mul_one]
      have := Nat.div_add_mod n B
      omega

/-- A number written with `n` base-`B` digits is below `B^n`. -/
theorem sum_digits_lt (B : Nat) (hB : 0 < B) (v : Nat → Nat) (hv : ∀ j, v j < B) :
    ∀ n, ∑ j ∈ range n, v j * B ^ j < B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hle : v n * B ^ n ≤ (B - 1) * B ^ n :=
        Nat.mul_le_mul_right _ (by have := hv n; omega)
      have : B ^ n * B = (B - 1) * B ^ n + B ^ n := by
        cases B with
        | zero => omega
        | succ b => simp; ring
      omega

/-- The number of words of `n` digits below `k` whose digits sum to `s`. -/
def codeCount (k n s : Nat) : Nat := (univ.filter fun x : Fin n → Fin k => ∑ i, (x i).val = s).card

/-- `(∑_d B^d)^n` sums `B` to the digit sum of every word. -/
theorem weight_pow (k n B : Nat) :
    (∑ d : Fin k, B ^ d.val) ^ n = ∑ x : Fin n → Fin k, B ^ ∑ i, (x i).val := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_pow_eq_pow_sum _ _ _

/-- The same sum, by digit sum: each `B^s` counted `codeCount k n s` times. -/
theorem sum_word_pow (k n B : Nat) :
    ∑ x : Fin n → Fin k, B ^ ∑ i, (x i).val =
      ∑ s ∈ range ((k - 1) * n + 1), codeCount k n s * B ^ s := by
  have hle (x : Fin n → Fin k) : ∑ i, (x i).val < (k - 1) * n + 1 := by
    have : ∑ i, (x i).val ≤ ∑ _i : Fin n, (k - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (x i).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [mul_comm] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin n → Fin k => ∑ i, (x i).val)
    (fun x _ => Finset.mem_range.mpr (hle x))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, codeCount, smul_eq_mul]

/-- **The count is a digit of a power**: with `k^n < B`, `codeCount k n s` is digit `s` of
`(∑_d B^d)^n` in base `B`. -/
theorem codeCount_eq_digit_of_lt {B k n : Nat} (hB : 0 < B) (hkn : k ^ n < B) (s : Nat)
    (hs : s ≤ (k - 1) * n) :
    codeCount k n s = (∑ d : Fin k, B ^ d.val) ^ n / B ^ s % B := by
  have hlt (s : Nat) : codeCount k n s < B := by
    refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hkn
  rw [weight_pow, sum_word_pow]
  exact (digit_of_sum B hB (codeCount k n) hlt _ s (by omega)).symm

/-- **The count is a digit of a power**: with `k^n < 2^129`, `codeCount k n s` is digit `s` of
`(∑_d base^d)^n` in base `base`. -/
theorem codeCount_eq_digit {k n : Nat} (hkn : k ^ n < base) (s : Nat) (hs : s ≤ (k - 1) * n) :
    codeCount k n s = (∑ d : Fin k, base ^ d.val) ^ n / base ^ s % base :=
  codeCount_eq_digit_of_lt (by decide) hkn s hs

end Common.Codeword
