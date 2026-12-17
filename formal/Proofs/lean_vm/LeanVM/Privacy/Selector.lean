module

public import LeanVM.Privacy.Eligibility
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Testing the frequency of a public rank

The prover tries up to 1024 independent lists, stopping after 64 passes.
Equivalently it can draw all 1024 and count passes. Only a list of positions
enters this test. No witness, native oracle reply or call input is sampled.
See `doc/zk/recursion/mixed.md`. An extra cutoff while drawing each list can
only reduce the chance of taking the fast path.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

/-- Product law of the outcomes of `n` independent tests with the same pass rate. -/
def outcomes (n : ℕ) (p : Law Bool) : Law (Fin n → Bool) where
  mass x := ∏ i, p.mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ ↦ p.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ p.mass b)]
    simp only [p.total, Finset.prod_const_one]

/-- The number of tests that passed, counting the unused tests too. -/
def passes {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

/-- Factoring the generating function over the independent draws. -/
theorem mean_pow_passes (p : Law Bool) (n : ℕ) (z : ℝ) :
    mean (outcomes n p) (fun x ↦ z ^ passes x) =
      (p.mass true * z + p.mass false) ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ p.mass b * z ^ (if b then 1 else 0))
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, pow_one, pow_zero, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at h
  exact h.symm

/-- A bound on the probability of any test dominated by a power of the pass count. -/
theorem selector_bound {n : ℕ} (p : Law Bool) (f : (Fin n → Bool) → ℝ)
    {z a b : ℝ} (ha : 0 < a) (h : ∀ x, f x * a ≤ z ^ passes x)
    (hb : (p.mass true * z + p.mass false) ^ n ≤ b * a) :
    mean (outcomes n p) f ≤ b := by
  apply le_of_mul_le_mul_right _ ha
  apply le_trans _ hb
  rw [← mean_pow_passes, mean, mean, Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) ((outcomes n p).nonneg x)

/-- A very rare rank pass gives negligible chance of choosing the fast path. -/
theorem rare_fast (p : Law Bool) (hp : p.mass true ≤ 1 / 400000) :
    mean (outcomes 1024 p) (fun x ↦ if 64 ≤ passes x then 1 else 0) ≤ (1 / 2 : ℝ) ^ 512 := by
  apply selector_bound (z := 1024) (a := (1024 : ℝ) ^ 64) p _ (by positivity)
  · intro x
    split
    · rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) ‹64 ≤ passes x›
    · rw [zero_mul]
      positivity
  have ht := p.total
  rw [Fintype.sum_bool] at ht
  have hl : 0 ≤ p.mass true * 1024 + p.mass false :=
    add_nonneg (mul_nonneg (p.nonneg true) (by norm_num)) (p.nonneg false)
  have hu : p.mass true * 1024 + p.mass false ≤ 17 / 16 := by linarith
  apply le_trans (pow_le_pow_left₀ hl hu 1024)
  rw [show 1024 = 8 * 128 from rfl, pow_mul]
  have h : (17 / 16 : ℝ) ^ 8 ≤ 2 := by norm_num
  apply le_trans (pow_le_pow_left₀ (by positivity) h 128)
  rw [one_div, inv_pow, show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul,
    show 10 * 64 = 512 + 128 from rfl, pow_add, inv_mul_cancel_left₀ (by positivity)]

/-- At pass probability at least one half, fewer than 64 passes are very unlikely. -/
theorem rare_slow (p : Law Bool) (hp : 1 / 2 ≤ p.mass true) :
    mean (outcomes 1024 p) (fun x ↦ if passes x < 64 then 1 else 0) ≤ (1 / 2 : ℝ) ^ 670 := by
  apply selector_bound (z := 1 / 16) (a := (1 / 16 : ℝ) ^ 63) p _ (by positivity)
  · intro x
    split
    · rw [one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_of_lt_succ ‹passes x < 64›)
    · rw [zero_mul]
      positivity
  have ht := p.total
  rw [Fintype.sum_bool] at ht
  have hl : 0 ≤ p.mass true * (1 / 16) + p.mass false :=
    add_nonneg (mul_nonneg (p.nonneg true) (by norm_num)) (p.nonneg false)
  have hu : p.mass true * (1 / 16) + p.mass false ≤ 17 / 32 := by linarith
  apply le_trans (pow_le_pow_left₀ hl hu 1024)
  rw [show 1024 = 32 * 32 from rfl, pow_mul]
  have h : (17 / 32 : ℝ) ^ 32 ≤ (1 / 2 : ℝ) ^ 29 := by norm_num
  apply le_trans (pow_le_pow_left₀ (by positivity) h 32)
  rw [← pow_mul, show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)

/-- Probability that all the fresh lists pass. This is a single outcome. -/
theorem all_pass (p : Law Bool) (n : ℕ) :
    (outcomes n p).mass (fun _ ↦ true) = p.mass true ^ n := by
  change (∏ _i : Fin n, p.mass true) = p.mass true ^ n
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The public timing test cannot often report all passes at a low true frequency. -/
theorem timing_test (p : Law Bool) (hp : p.mass true ≤ 49983 / 50000) :
    (outcomes 262144 p).mass (fun _ ↦ true) ≤ (1 / 2 : ℝ) ^ 128 := by
  have h₁ : p.mass true ^ 8 ≤ 249321 / 250000 :=
    (pow_le_pow_left₀ (p.nonneg true) hp 8).trans (by norm_num)
  have h₂ : (p.mass true ^ 8) ^ 8 ≤ 489239 / 500000 :=
    (pow_le_pow_left₀ (pow_nonneg (p.nonneg true) _) h₁ 8).trans (by norm_num)
  have h₃ : ((p.mass true ^ 8) ^ 8) ^ 8 ≤ 840251 / 1000000 :=
    (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (p.nonneg true) _) _) h₂ 8).trans (by norm_num)
  have hn := p.nonneg true
  have h₄ : (((p.mass true ^ 8) ^ 8) ^ 8) ^ 4 ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) h₃ 4).trans (by norm_num)
  rw [all_pass, show 262144 = 2048 * 128 from rfl, pow_mul]
  rw [← pow_mul, ← pow_mul, ← pow_mul] at h₄
  exact pow_le_pow_left₀ (by positivity) h₄ 128

end

end LeanVM.Privacy
