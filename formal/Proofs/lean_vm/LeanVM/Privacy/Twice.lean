module

public import LeanVM.Privacy.Retry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Private retries against a shared random permutation

Draw the environment once. Conditional on it, each trial uses fresh coins. Estimates
for one successful trial and for two successful trials with only the first observed
give a bound for the first success up to a cap. The environment may be the entire
native permutation. The failure view can include arbitrary replies from that same
permutation. The moment estimates for the protocol are separate obligations.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C X : Type*} [Fintype C] [Fintype X]

/-- The law after at most `n` independent trials in one fixed environment.
Use `good` on the first success and `bad` if every attempt fails. -/
def capped (θ : ℝ) (h : 0 ≤ θ ∧ θ ≤ 1) (good bad : Law X) (n : ℕ) : Law X where
  mass x := (1 - (1 - θ) ^ n) * good.mass x + (1 - θ) ^ n * bad.mass x
  nonneg x :=
    have h₀ := sub_nonneg.mpr h.2
    have h₁ := pow_le_one₀ (n := n) h₀ (sub_le_self _ h.1)
    add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (good.nonneg x))
      (mul_nonneg (pow_nonneg h₀ n) (bad.nonneg x))
  total := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Law.total, mul_one, sub_add_cancel]

/-- A bounded test on the capped experiment is a mixture over success and failure. -/
theorem mean_capped (θ : ℝ) (h : 0 ≤ θ ∧ θ ≤ 1) (good bad : Law X) (n : ℕ) (f : X → ℝ) :
    mean (capped θ h good bad n) f =
      (1 - (1 - θ) ^ n) * mean good f + (1 - θ) ^ n * mean bad f := by
  simp only [mean, capped, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The second moment bounds the error of the linear estimate for any success view. -/
private theorem accepted_bound {y z : ℝ} (hz : z ≤ 1) :
    z ≤ 2 * (y * z) - y ^ 2 * z + (1 - y) ^ 2 := by
  have h := mul_nonneg (sq_nonneg (1 - y)) (sub_nonneg.mpr hz)
  linarith only [h]

/-- Small success probabilities are charged to the squared deviation from one. -/
private theorem exhaust_bound {θ p : ℝ} (ht : 0 ≤ θ ∧ θ ≤ 1)
    (hp : 0 < p ∧ p ≤ 1) (n : ℕ) :
    (1 - θ) ^ n ≤ 4 * (1 - θ / p) ^ 2 + (1 - p / 2) ^ n := by
  have h₀ := sub_nonneg.mpr ht.2
  rcases le_total (p / 2) θ with h | h
  · exact (pow_le_pow_left₀ h₀ (sub_le_sub_left h 1) n).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)))
  have h₁ : 1 / 2 ≤ 1 - θ / p := by
    have h₂ : θ / p ≤ 1 / 2 := (div_le_iff₀ hp.1).mpr (by linarith)
    linarith
  have h₂ : 0 ≤ 1 - p / 2 := by linarith [hp.2]
  have h₃ := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h₁
  have h₄ := pow_le_one₀ (n := n) h₀ (sub_le_self _ ht.1)
  linarith only [h₃, h₄, pow_nonneg h₂ n]

/-- Average of a constant plus a multiple of a test. -/
private theorem mean_affine (c : Law C) (f : C → ℝ) (a b : ℝ) :
    mean c (fun i ↦ a * f i + b) = a * mean c f + b := by
  simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, c.total, one_mul]
  rw [Finset.mul_sum]
  simp only [mul_left_comm a]

/-- The first two moments control the mean square deviation of the relative pass rate. -/
theorem mean_deviation (c : Law C) {y : C → ℝ} {δ : ℝ}
    (h₁ : 1 - δ ≤ mean c y) (h₂ : mean c (fun i ↦ y i ^ 2) ≤ 1 + δ) :
    mean c (fun i ↦ (1 - y i) ^ 2) ≤ 3 * δ := by
  have h : mean c (fun i ↦ (1 - y i) ^ 2) =
      mean c (fun i ↦ (-2) * y i + 1) + mean c (fun i ↦ y i ^ 2) := by
    unfold mean
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h, mean_affine]
  linarith only [h₁, h₂]

/-- Exhaustion averaged over the common environment, using the two success estimates. -/
theorem mean_exhaust (c : Law C) {θ : C → ℝ} (ht : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {p δ : ℝ} (hp : 0 < p ∧ p ≤ 1) (n : ℕ)
    (h₁ : 1 - δ ≤ mean c (fun i ↦ θ i / p))
    (h₂ : mean c (fun i ↦ (θ i / p) ^ 2) ≤ 1 + δ) :
    mean c (fun i ↦ (1 - θ i) ^ n) ≤ 12 * δ + (1 - p / 2) ^ n := by
  calc
    _ ≤ mean c (fun i ↦ 4 * (1 - θ i / p) ^ 2 + (1 - p / 2) ^ n) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (exhaust_bound (ht i) hp n) (c.nonneg i)
    _ ≤ _ := by
      rw [mean_affine c (fun i ↦ (1 - θ i / p) ^ 2)]
      linarith only [mean_deviation c h₁ h₂]

/-- Normalize one and two successful trials by `p` and `p²`. The second experiment
shows only the first view. Sufficient bounds on both experiments imply statistical
closeness of the capped run, including arbitrary observation on exhaustion. -/
theorem tv_capped (c : Law C) {θ : C → ℝ} (ht : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {p δ : ℝ} (hp : 0 < p ∧ p ≤ 1) (n : ℕ) (good bad : C → Law X) (sim : Law X)
    (h₁ : 1 - δ ≤ mean c (fun i ↦ θ i / p))
    (h₂ : mean c (fun i ↦ (θ i / p) ^ 2) ≤ 1 + δ)
    (one : ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      mean c (fun i ↦ θ i / p * mean (good i) f) ≤ mean sim f + δ)
    (two : ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      mean sim f - δ ≤ mean c (fun i ↦ (θ i / p) ^ 2 * mean (good i) f)) :
    tv (step c fun i ↦ capped (θ i) (ht i) (good i) (bad i) n) sim ≤
      18 * δ + (1 - p / 2) ^ n := by
  let run i := capped (θ i) (ht i) (good i) (bad i) n
  let f := best (step c run) sim
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := best_bounds _ _
  let z i := mean (good i) f
  let y i := θ i / p
  have point (i : C) : mean (run i) f ≤
      2 * (y i * z i) - y i ^ 2 * z i + (1 - y i) ^ 2 + (1 - θ i) ^ n := by
    have hz := mean_bounds (good i) hf
    have hb := (mean_bounds (bad i) hf).2
    have hr := pow_nonneg (sub_nonneg.mpr (ht i).2) n
    unfold run
    rw [mean_capped]
    exact (add_le_add (mul_le_of_le_one_left hz.1 (sub_le_self _ hr))
      (mul_le_of_le_one_right hr hb)).trans
      (add_le_add_left (accepted_bound (y := y i) hz.2) _)
  have avg : mean (step c run) f ≤
      2 * mean c (fun i ↦ y i * z i) - mean c (fun i ↦ y i ^ 2 * z i) +
      mean c (fun i ↦ (1 - y i) ^ 2) + mean c (fun i ↦ (1 - θ i) ^ n) := by
    rw [mean_step]
    unfold mean
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (point i) (c.nonneg i)).trans_eq (by ring)
  rw [tv_eq_best]
  change mean (step c run) f - mean sim f ≤ _
  linarith only [avg, one f hf, two f hf, mean_deviation c h₁ h₂, mean_exhaust c ht hp n h₁ h₂]

end

end LeanVM.Privacy
