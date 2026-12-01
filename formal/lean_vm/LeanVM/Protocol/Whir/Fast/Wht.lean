/-
  LeanVM.Protocol.Whir.Fast.Wht

  The Walsh–Hadamard transform in a commutative group, written multiplicatively, and its
  convolution theorem.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# The Walsh–Hadamard transform in a commutative group

For `f : ℕ → G`, `G` a commutative group written multiplicatively, stage `s` (`whStage`) pairs
the positions `p` and `p + 2^s` (bit `s` of `p` clear) and maps `(a, b)` to `(a·b, a/b)`; the
stages `0, …, s − 1` (`wht s`) give, at `p`, the product of `f` over the block of `2^s` positions
of `p`, each to the sign `±1` of its common bits with `p` below `s` (`whSign`, `wht_eq`):

  `wht s f p = ∏_{j < 2^s} f(2^s·⌊p/2^s⌋ + j)^(whSign s p j)`.

The signs of a fixed `u ≠ 0` below `2^s` sum to `0` over the `2^s` positions (`sum_whSign`), so
transforming twice convolves (`wht_conv`): with `H = wht N h` and the counts
`A(k) = Σ_{t ∈ T} whSign N k t`,

  `wht N (k ↦ H(k)^A(k)) p = ∏_{t ∈ T} h(p ⊕ t)^(2^N)`   for `p < 2^N`, `T ⊆ [0, 2^N)`.

In `Multiplicative ℤ` this is the integer transform (the counts `A` themselves); in `K^×` it is
the locator's values (`Fast/LocatorWht.lean`).
-/

namespace LeanVM.Protocol.Whir.Fast

open Finset

@[expose] public section

/-! ## Signs -/

/-- `(-1)^|{i < s : bit i of a and of b}|`. -/
def whSign (s a b : ℕ) : ℤ := ∏ i ∈ range s, if a.testBit i && b.testBit i then -1 else 1

theorem whSign_zero (a b : ℕ) : whSign 0 a b = 1 := rfl

theorem whSign_succ (s a b : ℕ) : whSign (s + 1) a b =
    whSign s a b * if a.testBit s && b.testBit s then -1 else 1 := prod_range_succ _ _

theorem whSign_comm (s a b : ℕ) : whSign s a b = whSign s b a :=
  prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]

theorem whSign_congr_left {s a a' : ℕ} (h : ∀ i < s, a.testBit i = a'.testBit i) (b : ℕ) :
    whSign s a b = whSign s a' b :=
  prod_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

theorem whSign_congr_right {s b b' : ℕ} (a : ℕ) (h : ∀ i < s, b.testBit i = b'.testBit i) :
    whSign s a b = whSign s a b' :=
  prod_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

/-- The bits below `s` of `2^s + a` are those of `a`. -/
theorem testBit_two_pow_add_low {s i : ℕ} (hi : i < s) (a : ℕ) :
    (2 ^ s + a).testBit i = a.testBit i := Nat.testBit_two_pow_add_gt hi a

theorem whSign_two_pow_add_left (s a b : ℕ) : whSign s (2 ^ s + a) b = whSign s a b :=
  whSign_congr_left (fun _ hi ↦ testBit_two_pow_add_low hi a) b

theorem whSign_two_pow_add_right (s a b : ℕ) : whSign s a (2 ^ s + b) = whSign s a b :=
  whSign_congr_right a fun _ hi ↦ testBit_two_pow_add_low hi b

theorem whSign_mul_self (s a b : ℕ) : whSign s a b * whSign s a b = 1 := by
  rw [whSign, ← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ by split <;> norm_num

/-- Signs multiply as the bits add. -/
theorem whSign_mul_xor (s k a b : ℕ) : whSign s k a * whSign s k b = whSign s k (a ^^^ b) := by
  rw [whSign, whSign, whSign, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_xor]
  cases k.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> norm_num

theorem nat_xor_eq_zero {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl
    exact Nat.xor_self a

/-- **The signs of `u` sum to `2^s` if `u`'s bits below `s` vanish, to `0` otherwise.** -/
theorem sum_whSign : ∀ (s u : ℕ), u < 2 ^ s →
    ∑ k ∈ range (2 ^ s), whSign s k u = if u = 0 then (2 ^ s : ℤ) else 0
  | 0, u, hu => by
    obtain rfl : u = 0 := by simpa using hu
    simp [whSign_zero]
  | s + 1, u, hu => by
    rw [pow_succ, mul_two, sum_range_add]
    have h1 : ∀ k ∈ range (2 ^ s), whSign (s + 1) k u = whSign s (k % 2 ^ s) (u % 2 ^ s) := by
      intro k hk
      have hk' := mem_range.mp hk
      rw [whSign_succ, Nat.testBit_lt_two_pow hk', Bool.false_and, ite_eq_right (by decide),
        mul_one, Nat.mod_eq_of_lt hk']
      exact whSign_congr_right k fun i hi ↦ by rw [Nat.testBit_mod_two_pow, decide_eq_true hi,
        Bool.true_and]
    have h2 : ∀ k ∈ range (2 ^ s), whSign (s + 1) (2 ^ s + k) u =
        whSign s k (u % 2 ^ s) * if u.testBit s then -1 else 1 := by
      intro k hk
      have hk' := mem_range.mp hk
      rw [whSign_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk', Bool.not_false,
        Bool.true_and, whSign_two_pow_add_left]
      congr 1
      exact whSign_congr_right k fun i hi ↦ by rw [Nat.testBit_mod_two_pow, decide_eq_true hi,
        Bool.true_and]
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_mul]
    have hmod : ∀ k ∈ range (2 ^ s), k % 2 ^ s = k := fun k hk ↦ Nat.mod_eq_of_lt (mem_range.mp hk)
    rw [sum_congr rfl fun k hk ↦ by rw [hmod k hk]]
    have hs := sum_whSign s (u % 2 ^ s) (Nat.mod_lt _ (Nat.two_pow_pos s))
    rw [hs]
    have hdec := Nat.div_add_mod u (2 ^ s)
    have hb : u / 2 ^ s < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
      rw [pow_succ] at hu
      omega
    have hbit : u.testBit s = decide (u / 2 ^ s % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hcase : u / 2 ^ s = 0 ∨ u / 2 ^ s = 1 := by
      generalize u / 2 ^ s = a at hb
      omega
    rcases hcase with h0 | h1'
    · have hbs : u.testBit s = false := by rw [hbit, h0]; decide
      have hu' : u % 2 ^ s = u := by
        rw [h0, mul_zero, zero_add] at hdec
        exact hdec
      rw [hbs, hu']
      by_cases hu0 : u = 0
      · simp only [hu0, ite_true, Bool.false_eq_true, ite_false, mul_one]
        ring
      · simp [hu0]
    · have hbs : u.testBit s = true := by rw [hbit, h1']; decide
      have hne : u ≠ 0 := by
        intro h
        rw [h, Nat.zero_div] at h1'
        exact absurd h1' (by decide)
      rw [hbs, ite_eq_right hne]
      simp

/-! ## The transform -/

variable {G : Type*} [CommGroup G]

/-- **Stage `s`**: positions `p` and `p + 2^s`, bit `s` of `p` clear, map `(a, b)` to
`(a·b, a/b)`. -/
def whStage (s : ℕ) (f : ℕ → G) (p : ℕ) : G :=
  if p.testBit s then f (p - 2 ^ s) * (f p)⁻¹ else f p * f (p + 2 ^ s)

/-- **The transform**: stages `0, …, s − 1`. -/
def wht : ℕ → (ℕ → G) → ℕ → G
  | 0, f => f
  | s + 1, f => whStage s (wht s f)

theorem wht_zero (f : ℕ → G) : wht 0 f = f := rfl

theorem wht_succ (s : ℕ) (f : ℕ → G) : wht (s + 1) f = whStage s (wht s f) := rfl

/-- The block of `p + 2^s` (bit `s` of `p` clear) follows `p`'s. -/
theorem div_add_two_pow (s p : ℕ) : (p + 2 ^ s) / 2 ^ s = p / 2 ^ s + 1 :=
  Nat.add_div_right p (Nat.two_pow_pos s)

/-- **The transform's closed form.** -/
theorem wht_eq : ∀ (s : ℕ) (f : ℕ → G) (p : ℕ),
    wht s f p = ∏ j ∈ range (2 ^ s), f (2 ^ s * (p / 2 ^ s) + j) ^ whSign s p j
  | 0, f, p => by simp [wht_zero, whSign_zero]
  | s + 1, f, p => by
    have ih := wht_eq s f
    have hX := Nat.two_pow_pos s
    have hdiv : p / 2 ^ (s + 1) = p / 2 ^ s / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hbit : p.testBit s = decide (p / 2 ^ s % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hsplit : ∀ F : ℕ → G, ∏ j ∈ range (2 ^ (s + 1)), F j =
        (∏ j ∈ range (2 ^ s), F j) * ∏ j ∈ range (2 ^ s), F (2 ^ s + j) := fun F ↦ by
      rw [pow_succ, mul_two, prod_range_add]
    rw [wht_succ, whStage, hsplit, hdiv]
    by_cases hb : p.testBit s
    · -- `p` is the upper of its pair
      rw [ite_eq_left hb]
      have hd : p / 2 ^ s % 2 = 1 := by simpa [hbit] using hb
      have hge : 2 ^ s ≤ p := Nat.ge_two_pow_of_testBit hb
      have hq : (p - 2 ^ s) / 2 ^ s = p / 2 ^ s - 1 := by
        have h := div_add_two_pow s (p - 2 ^ s)
        rw [Nat.sub_add_cancel hge] at h
        generalize p / 2 ^ s = a at h ⊢
        generalize (p - 2 ^ s) / 2 ^ s = b at h ⊢
        omega
      have hb1 : 2 ^ s * (p / 2 ^ s) = 2 ^ (s + 1) * (p / 2 ^ s / 2) + 2 ^ s := by
        have : p / 2 ^ s = 2 * (p / 2 ^ s / 2) + 1 := by
          generalize p / 2 ^ s = a at hd ⊢
          omega
        conv_lhs => rw [this]
        ring
      have hb0 : 2 ^ s * (p / 2 ^ s - 1) = 2 ^ (s + 1) * (p / 2 ^ s / 2) := by
        have : p / 2 ^ s - 1 = 2 * (p / 2 ^ s / 2) := by
          generalize p / 2 ^ s = a at hd ⊢
          omega
        rw [this]
        ring
      rw [ih, ih, hq, hb0, hb1, ← prod_inv_distrib]
      congr 1
      · refine prod_congr rfl fun j hj ↦ ?_
        have hj' := mem_range.mp hj
        rw [whSign_succ, Nat.testBit_lt_two_pow hj', Bool.and_false, ite_eq_right (by decide),
          mul_one]
        congr 1
        refine whSign_congr_left (fun i hi ↦ ?_) j
        have := testBit_two_pow_add_low hi (p - 2 ^ s)
        rw [Nat.add_sub_cancel' hge] at this
        exact this.symm
      · refine prod_congr rfl fun j hj ↦ ?_
        have hj' := mem_range.mp hj
        rw [whSign_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj', Bool.not_false,
          hb, Bool.true_and, ite_eq_left rfl, whSign_two_pow_add_right, mul_neg_one, zpow_neg,
          ← add_assoc]
    · -- `p` is the lower of its pair
      rw [ite_eq_right hb]
      have hd : p / 2 ^ s % 2 = 0 := by
        have : ¬ (p / 2 ^ s % 2 = 1) := by simpa [hbit] using hb
        generalize p / 2 ^ s = a at this ⊢
        omega
      have hb0 : 2 ^ s * (p / 2 ^ s) = 2 ^ (s + 1) * (p / 2 ^ s / 2) := by
        have : p / 2 ^ s = 2 * (p / 2 ^ s / 2) := by
          generalize p / 2 ^ s = a at hd ⊢
          omega
        conv_lhs => rw [this]
        ring
      have hb1 : 2 ^ s * (p / 2 ^ s + 1) = 2 ^ (s + 1) * (p / 2 ^ s / 2) + 2 ^ s := by
        rw [mul_add, mul_one, hb0]
      rw [ih, ih, div_add_two_pow, hb0, hb1]
      congr 1
      · refine prod_congr rfl fun j hj ↦ ?_
        have hj' := mem_range.mp hj
        rw [whSign_succ, Nat.testBit_lt_two_pow hj', Bool.and_false, ite_eq_right (by decide),
          mul_one]
      · refine prod_congr rfl fun j hj ↦ ?_
        rw [whSign_succ, Nat.testBit_two_pow_add_eq, Bool.eq_false_iff.mpr hb, Bool.false_and,
          ite_eq_right (by decide), mul_one, whSign_two_pow_add_right, ← add_assoc]
        congr 1
        exact whSign_congr_left (fun i hi ↦ by
          rw [add_comm]; exact testBit_two_pow_add_low hi p) j

/-- On `[0, 2^N)` the transform is one block. -/
theorem wht_eq_of_lt {N : ℕ} (f : ℕ → G) {p : ℕ} (hp : p < 2 ^ N) :
    wht N f p = ∏ j ∈ range (2 ^ N), f j ^ whSign N p j := by
  rw [wht_eq, Nat.div_eq_of_lt hp, mul_zero]
  simp only [zero_add]

/-- A product of powers of one element is the power of the sum. -/
theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (a : G) (e : ι → ℤ) :
    ∏ i ∈ s, a ^ e i = a ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add]

/-- **The convolution theorem**: transforming `h`, raising entry `k` to the count
`Σ_{t ∈ T} whSign N k t` and transforming again gives `∏_{t ∈ T} h(p ⊕ t)^(2^N)`. -/
theorem wht_conv {N : ℕ} (h : ℕ → G) (T : Finset ℕ) (hT : ∀ t ∈ T, t < 2 ^ N) {p : ℕ}
    (hp : p < 2 ^ N) :
    wht N (fun k ↦ wht N h k ^ ∑ t ∈ T, whSign N k t) p =
      ∏ t ∈ T, h (p ^^^ t) ^ (2 ^ N : ℤ) := by
  classical
  set D := range (2 ^ N)
  -- expand both transforms
  have h1 : wht N (fun k ↦ wht N h k ^ ∑ t ∈ T, whSign N k t) p =
      ∏ k ∈ D, ∏ q ∈ D, h q ^ (whSign N k q * (∑ t ∈ T, whSign N k t) * whSign N p k) := by
    rw [wht_eq_of_lt _ hp]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [wht_eq_of_lt _ (mem_range.mp hk), ← zpow_mul, ← prod_zpow]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← zpow_mul, mul_assoc]
  rw [h1, prod_comm]
  -- the exponent of `h q`
  have hexp : ∀ q ∈ D, ∑ k ∈ D, whSign N k q * (∑ t ∈ T, whSign N k t) * whSign N p k =
      ∑ t ∈ T, if q = p ^^^ t then (2 ^ N : ℤ) else 0 := by
    intro q hq
    have hq' := mem_range.mp hq
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' := hT t ht
    have hs : ∀ k ∈ D, whSign N k q * whSign N k t * whSign N p k =
        whSign N k (q ^^^ (p ^^^ t)) := fun k _ ↦ by
      rw [whSign_comm N p k, whSign_mul_xor, whSign_mul_xor, Nat.xor_assoc, Nat.xor_comm t p]
    rw [sum_congr rfl hs, sum_whSign N _ (Nat.xor_lt_two_pow hq' (Nat.xor_lt_two_pow hp ht'))]
    congr 1
    exact propext nat_xor_eq_zero
  rw [prod_congr rfl fun q hq ↦ by
    rw [prod_zpow_eq_zpow_sum, hexp q hq, ← prod_zpow_eq_zpow_sum]]
  rw [prod_comm]
  refine prod_congr rfl fun t ht ↦ ?_
  have hmem : p ^^^ t ∈ D := mem_range.mpr (Nat.xor_lt_two_pow hp (hT t ht))
  rw [prod_congr rfl fun q _ ↦ show h q ^ (if q = p ^^^ t then (2 ^ N : ℤ) else 0) =
      if q = p ^^^ t then h q ^ (2 ^ N : ℤ) else 1 by split_ifs <;> simp]
  rw [prod_ite_eq' D (p ^^^ t), ite_eq_left hmem]

end

end LeanVM.Protocol.Whir.Fast
