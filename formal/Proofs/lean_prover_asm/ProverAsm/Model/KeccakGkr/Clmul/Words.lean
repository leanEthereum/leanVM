module

public import Spec.Prover.KeccakLayer
public import ProverAsm.Field.Clmul

/-!
# Words as polynomials

The Keccak GKR prover keeps binary polynomials as runs of `u64` words, word `i` the coefficients of
`x^(64 i) .. x^(64 i + 63)` (`wordsPoly`), and sums 128-bit carry-less products into them at word
offsets (`basis::carry`, `carry`). This file reads both as polynomials over `GF(2)`: a word's bits
are its coefficients (`coeff_toPoly`), a 128-bit product is its low word plus `x^64` times its high
word (`toPoly_lo_hi`), and a run of words is determined by its polynomial (`wordsPoly_inj`).

It also ties the specification's carry-less product on numbers, `KeccakGkr.clmul`, to Kraken's
on bit vectors: `(BitVec.clmul a b).toNat = clmul w a.toNat b.toNat` (`toNat_clmul`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-! ## Bits as coefficients -/

/-- Coefficient `n` of a word's polynomial is its bit `n`. -/
theorem coeff_toPoly {w : ℕ} (v : BitVec w) (n : ℕ) :
    (toPoly v).coeff n = if v.getLsbD n then 1 else 0 := by
  rw [toPoly_coeff]
  by_cases h : n < w
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte, BitVec.getLsbD_of_ge v n (by omega)]; rfl

theorem toPoly_zero' (w : ℕ) : toPoly (0#w) = 0 := toPoly_zero_eq_zero

theorem toPoly_eq_zero {w : ℕ} {v : BitVec w} (h : toPoly v = 0) : v = 0#w :=
  eq_of_toPoly_eq (by rw [h, toPoly_zero'])

/-- The polynomial of `hi ++ lo`. -/
theorem toPoly_append {m n : ℕ} (x : BitVec m) (y : BitVec n) :
    toPoly (x ++ y) = toPoly y + X ^ n * toPoly x := by
  ext c
  rw [coeff_add, coeff_X_pow_mul', coeff_toPoly, coeff_toPoly, BitVec.getLsbD_append]
  by_cases hc : c < n
  · simp [hc, coeff_toPoly]
  · simp only [hc, ite_false, show n ≤ c by omega, ite_true, coeff_toPoly,
      BitVec.getLsbD_of_ge y c (by omega), Bool.false_eq_true, zero_add]

/-- The low word of a 128-bit value. -/
def lo (p : BitVec 128) : BitVec 64 := p.setWidth 64

/-- The high word of a 128-bit value. -/
def hi (p : BitVec 128) : BitVec 64 := (p >>> 64).setWidth 64

theorem hi_append_lo (p : BitVec 128) : hi p ++ lo p = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [BitVec.getLsbD_append, hi, lo]
  by_cases h : i < 64
  · simp [h]
  · simp [h, BitVec.getLsbD_ushiftRight, show i - 64 < 64 by omega,
      show 64 + (i - 64) = i by omega]

/-- **A 128-bit value is its low word plus `x^64` times its high word.** -/
theorem toPoly_lo_hi (p : BitVec 128) : toPoly p = toPoly (lo p) + X ^ 64 * toPoly (hi p) := by
  conv_lhs => rw [← hi_append_lo p]
  exact toPoly_append _ _

theorem lo_xor (p q : BitVec 128) : lo (p ^^^ q) = lo p ^^^ lo q := BitVec.setWidth_xor

theorem hi_xor (p q : BitVec 128) : hi (p ^^^ q) = hi p ^^^ hi q := by
  rw [hi, hi, hi, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

theorem toPoly_xor' {w : ℕ} (a b : BitVec w) : toPoly (a ^^^ b) = toPoly a + toPoly b :=
  toPoly_xor a b

/-! ## Degrees -/

theorem natDegree_toPoly_lt {w : ℕ} (hw : 0 < w) (v : BitVec w) : (toPoly v).natDegree < w := by
  by_cases h : toPoly v = 0
  · rw [h, natDegree_zero]; exact hw
  · exact (natDegree_lt_iff_degree_lt h).2 (toPoly_degree_lt_w hw v)

theorem natDegree_toPoly_le {w : ℕ} (v : BitVec w) : (toPoly v).natDegree ≤ w - 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have : toPoly v = 0 := by
      ext c; rw [coeff_toPoly, BitVec.getLsbD_of_ge v c (Nat.zero_le c)]; simp
    rw [this, natDegree_zero]
  · have := natDegree_toPoly_lt hw v; omega

theorem natDegree_toPoly_le_of_lt {w d : ℕ} (v : BitVec w) (h : v.toNat < 2 ^ (d + 1)) :
    (toPoly v).natDegree ≤ d := by
  by_cases h0 : toPoly v = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le d
  · have := (natDegree_lt_iff_degree_lt h0).2 (toPoly_degree_of_lt_two_pow v h)
    omega

/-- A 128-bit value whose polynomial has degree below `64` is its low word. -/
theorem toPoly_lo_of_natDegree {p : BitVec 128} (h : (toPoly p).natDegree < 64) :
    toPoly (lo p) = toPoly p := by
  have hhi : toPoly (hi p) = 0 := by
    ext c
    have hc := congrArg (fun q ↦ q.coeff (64 + c)) (toPoly_lo_hi p)
    simp only [coeff_add, coeff_X_pow_mul', show 64 ≤ 64 + c from Nat.le_add_right 64 c, ite_true,
      show 64 + c - 64 = c by omega] at hc
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_toPoly (lo p),
      BitVec.getLsbD_of_ge _ _ (by omega)] at hc
    simpa using hc.symm
  rw [toPoly_lo_hi p, hhi, mul_zero, add_zero]

/-- **The low word of a product of two values under `2^32` is the whole product.** -/
theorem toPoly_lo_clmul {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    toPoly (lo (BitVec.clmul a b)) = toPoly a * toPoly b := by
  rw [toPoly_lo_of_natDegree, toPoly_clmul]
  rw [toPoly_clmul]
  have h1 := natDegree_toPoly_le_of_lt a (d := 31) ha
  have h2 := natDegree_toPoly_le_of_lt b (d := 31) hb
  exact (natDegree_mul_le).trans_lt (by omega)

/-! ## Runs of words -/

/-- The polynomial of the words `f 0, …, f (n - 1)`, word `i` at `x^(64 i)`. -/
noncomputable def wordsPoly (n : ℕ) (f : ℕ → BitVec 64) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, X ^ (64 * i) * toPoly (f i)

theorem wordsPoly_succ (n : ℕ) (f : ℕ → BitVec 64) :
    wordsPoly (n + 1) f = wordsPoly n f + X ^ (64 * n) * toPoly (f n) :=
  Finset.sum_range_succ _ _

theorem wordsPoly_congr {n : ℕ} {f g : ℕ → BitVec 64} (h : ∀ i < n, f i = g i) :
    wordsPoly n f = wordsPoly n g :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

/-- Coefficient `64 i + t` of a run of words is bit `t` of word `i`. -/
theorem coeff_wordsPoly {n i t : ℕ} (f : ℕ → BitVec 64) (hi : i < n) (ht : t < 64) :
    (wordsPoly n f).coeff (64 * i + t) = (toPoly (f i)).coeff t := by
  rw [wordsPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [coeff_X_pow_mul', show 64 * i ≤ 64 * i + t by omega, ↓reduceIte,
      show 64 * i + t - 64 * i = t by omega]
  · intro j _ hj
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_toPoly, BitVec.getLsbD_of_ge _ _ (by
        rcases Nat.lt_or_gt_of_ne hj with hj | hj <;> omega)]
      simp
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- **A run of words is determined by its polynomial.** -/
theorem wordsPoly_inj {n : ℕ} {f g : ℕ → BitVec 64} (h : wordsPoly n f = wordsPoly n g) :
    ∀ i < n, f i = g i := by
  intro i hi
  apply eq_of_toPoly_eq
  ext t
  by_cases ht : t < 64
  · rw [← coeff_wordsPoly f hi ht, ← coeff_wordsPoly g hi ht, h]
  · rw [coeff_toPoly, coeff_toPoly, BitVec.getLsbD_of_ge _ _ (by omega),
      BitVec.getLsbD_of_ge _ _ (by omega)]

/-- A run of `n > 0` words has degree below `64 n`. -/
theorem natDegree_wordsPoly_lt {n : ℕ} (hn : 0 < n) (f : ℕ → BitVec 64) :
    (wordsPoly n f).natDegree < 64 * n := by
  refine Nat.lt_of_le_sub_one (by omega) (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_)
  have := Finset.mem_range.1 hi
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_X_pow_le (R := ZMod 2) (64 * i)
  have h2 := natDegree_toPoly_le (f i)
  omega

/-- The last word of a run whose polynomial has no coefficient from `x^(64 n)` on is zero. -/
theorem last_eq_zero {n : ℕ} {f : ℕ → BitVec 64}
    (h : (wordsPoly (n + 1) f).natDegree < 64 * n) : f n = 0#64 := by
  apply toPoly_eq_zero
  ext t
  by_cases ht : t < 64
  · rw [← coeff_wordsPoly f (Nat.lt_succ_self n) ht,
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h (by omega)),
      coeff_zero]
  · rw [coeff_toPoly, BitVec.getLsbD_of_ge _ _ (by omega)]; simp

/-! ## `basis::carry` -/

/-- **`basis::carry`** (`basis.rs:111`): word `i` of `acc` added at words `i` and `i + 1`, a 128-bit
value per word offset. Word `j` of the result is `out j`, for `j ≤ n`. -/
def carry (n : ℕ) (acc : ℕ → BitVec 128) : ℕ → BitVec 64 :=
  (List.range n).foldl (fun out i ↦
    let out := Function.update out i (out i ^^^ lo (acc i))
    Function.update out (i + 1) (out (i + 1) ^^^ hi (acc i))) fun _ ↦ 0#64

/-- `carry`'s words: the low word of `acc i` and the high word of `acc (i - 1)`. -/
theorem carry_eq (n : ℕ) (acc : ℕ → BitVec 128) (j : ℕ) :
    carry n acc j = (if j < n then lo (acc j) else 0#64) ^^^
      (if 0 < j ∧ j ≤ n then hi (acc (j - 1)) else 0#64) := by
  induction n generalizing j with
  | zero => simp [carry]; intros; omega
  | succ n ih =>
    rw [carry, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← carry]
    simp only [Function.update_apply]
    by_cases h1 : j = n + 1
    · subst h1
      simp only [ite_true, ih, show ¬ n + 1 = n by omega, ite_false]
      simp
    · by_cases h2 : j = n
      · subst h2
        simp only [h1, ite_false, ite_true, ih]
        by_cases h0 : 0 < j <;> simp [h0, BitVec.xor_comm (lo (acc j))]
      · simp only [h1, h2, ite_false, ih]
        congr 1 <;> congr 1 <;> apply propext <;> omega

/-- **`carry`'s words are the sum of `acc i · x^(64 i)`.** -/
theorem wordsPoly_carry (n : ℕ) (acc : ℕ → BitVec 128) :
    wordsPoly (n + 1) (carry n acc) = ∑ i ∈ Finset.range n, X ^ (64 * i) * toPoly (acc i) := by
  induction n with
  | zero => simp [wordsPoly, carry_eq, toPoly_zero']
  | succ n ih =>
    have hcarry : ∀ j < n + 1, carry (n + 1) acc j = carry n acc j ^^^
        (if j = n then lo (acc n) else 0#64) := by
      intro j hj
      rw [carry_eq, carry_eq]
      by_cases h : j = n
      · subst h; simp [BitVec.xor_comm]
      · simp only [h, ite_false, BitVec.xor_zero]
        congr 1 <;> congr 1 <;> apply propext <;> omega
    have hlast : carry (n + 1) acc (n + 1) = hi (acc n) := by rw [carry_eq]; simp
    have hlast' : carry n acc n = (if 0 < n then hi (acc (n - 1)) else 0#64) := by
      rw [carry_eq]; simp
    rw [wordsPoly_succ, wordsPoly_congr hcarry, hlast, Finset.sum_range_succ, ← ih,
      wordsPoly_succ, wordsPoly_succ n]
    have hsplit : wordsPoly n (fun j ↦ carry n acc j ^^^ if j = n then lo (acc n) else 0#64) =
        wordsPoly n (carry n acc) :=
      wordsPoly_congr fun j hj ↦ by simp [show j ≠ n by omega]
    rw [hsplit]
    simp only [ite_true, toPoly_xor', toPoly_lo_hi (acc n), mul_add, show 64 * (n + 1) = 64 * n + 64
      by ring, pow_add, mul_assoc]
    ring

/-! ## The specification's carry-less product -/

open LeanVM.Prover.KeccakGkr in
/-- `KeccakGkr.clmul` adds the factors' bits from the low one up: one more bit adds `b·x^k`. -/
theorem clmul_succ (k a b : ℕ) :
    clmul (k + 1) a b = clmul k a b ^^^ (if a.testBit k then b <<< k else 0) := by
  induction k generalizing a with
  | zero => simp [clmul, Nat.testBit_zero]
  | succ k ih =>
    have h1 : clmul (k + 2) a b = (if a % 2 = 1 then b else 0) ^^^ (clmul (k + 1) (a / 2) b <<< 1) :=
      rfl
    have h2 : clmul (k + 1) a b = (if a % 2 = 1 then b else 0) ^^^ (clmul k (a / 2) b <<< 1) := rfl
    have h3 : (if a.testBit (k + 1) then b <<< k else 0) <<< 1 =
        if a.testBit (k + 1) then b <<< (k + 1) else 0 := by
      split_ifs <;> simp [Nat.shiftLeft_add]
    rw [h1, h2, ih (a / 2), Nat.shiftLeft_xor_distrib, Nat.testBit_div_two, h3, Nat.xor_assoc]

open LeanVM.Prover.KeccakGkr in
/-- Kraken's fold over the bits of `b`, read on numbers. -/
theorem toNat_clmulFold {w : ℕ} (a b : BitVec w) :
    ∀ k ≤ w, ((List.range k).foldl (fun acc i ↦
      if b.getLsbD i then acc ^^^ (a.setWidth (2 * w) <<< i) else acc) 0#(2 * w)).toNat =
      clmul k b.toNat a.toNat := by
  intro k hk
  induction k with
  | zero => simp [clmul]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, clmul_succ,
      BitVec.testBit_toNat, ← ih (by omega)]
    split_ifs
    · rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]
      calc a.toNat * 2 ^ k < 2 ^ w * 2 ^ k := Nat.mul_lt_mul_of_pos_right a.isLt (by positivity)
        _ = 2 ^ (w + k) := (pow_add 2 w k).symm
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · simp

open LeanVM.Prover.KeccakGkr in
/-- **Kraken's carry-less product is the specification's**, on the words' values. -/
theorem toNat_clmul {w : ℕ} (a b : BitVec w) :
    (BitVec.clmul a b).toNat = clmul w a.toNat b.toNat := by
  rw [clmul_comm, BitVec.clmul, toNat_clmulFold b a w le_rfl]

end

end ProverAsm.Model.KeccakGkr.Clmul
