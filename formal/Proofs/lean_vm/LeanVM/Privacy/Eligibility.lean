module

public import LeanVM.Privacy.Retry
import Mathlib.Tactic.Ring

/-!
# Rejection after a public query test

Draw the query list first. On each eligible list the distance per attempt, including
the pass indicator, is at most `a`. The chance of passing on that list is at least `b`.
On every other list both procedures reject. The resulting bound on distance works
even when the chance of eligibility is zero. A bound on exhaustion needs a separate
lower bound on eligibility. These lemmas concern independent trials.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C X : Type*} [Fintype C] [Fintype X]

/-- Mixing over a common list can only reduce the mean distance on that list. -/
theorem tv_mixture (p : Law C) (K L : C → Law X) :
    tv (step p K) (step p L) ≤ mean p (fun c ↦ tv (K c) (L c)) := by
  rw [tv_eq_best, mean_step, mean_step]
  unfold mean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (mean_sub_le_tv _ _ (best_bounds _ _)) (p.nonneg c)

/-- The chance of passing is the mean of the chances at each list. -/
theorem pass_step (p : Law C) (K : C → Law (Option X)) :
    1 - reject (step p K) = mean p (fun c ↦ 1 - reject (K c)) := by
  simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, p.total, reject, step]

/-- A common eligibility weight gives a lower bound on the overall pass probability. -/
theorem pass_lower (p : Law C) (K : C → Law (Option X)) {w : C → ℝ} {b : ℝ}
    (hb : ∀ c, w c * b ≤ 1 - reject (K c)) :
    mean p w * b ≤ 1 - reject (step p K) := by
  rw [pass_step]
  unfold mean
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb c) (p.nonneg c)

/-- The common weight cancels for every cap, without dividing by its mean. -/
theorem tv_retry_eligible [DecidableEq X] (p : Law C) (K L : C → Law (Option X))
    {w : C → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (heq : ∀ c, reject (K c) = reject (L c))
    (herr : ∀ c, tv (K c) (L c) ≤ w c * a)
    (hpass : ∀ c, w c * b ≤ 1 - reject (K c)) (n : ℕ) :
    tv (retry (step p K) n) (retry (step p L) n) ≤ a / b := by
  have hr : reject (step p K) = reject (step p L) := by
    change (∑ c, p.mass c * reject (K c)) = ∑ c, p.mass c * reject (L c)
    simp only [heq]
  have he : tv (step p K) (step p L) ≤ mean p w * a := by
    refine (tv_mixture p K L).trans ?_
    unfold mean
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (herr c) (p.nonneg c)
  have h := reject_bounds (step p K)
  have ht := (trials_bounds h n).1
  rw [tv_retry _ _ hr, le_div_iff₀ hb]
  calc
    _ ≤ trials (reject (step p K)) n * (mean p w * a) * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) hb.le
    _ = trials (reject (step p K)) n * (mean p w * b) * a := by ring
    _ ≤ trials (reject (step p K)) n * (1 - reject (step p K)) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pass_lower p K hpass) ht) ha
    _ ≤ a := by
      rw [trials_mul]
      exact mul_le_of_le_one_left ha (sub_le_self _ (pow_nonneg h.1 n))

/-- A positive common pass bound also controls exhaustion. -/
theorem reject_retry_eligible [DecidableEq X] (p : Law C) (K : C → Law (Option X))
    {w : C → ℝ} {b : ℝ} (hpass : ∀ c, w c * b ≤ 1 - reject (K c)) (n : ℕ) :
    reject (retry (step p K) n) ≤ (1 - mean p w * b) ^ n := by
  rw [reject_retry]
  exact pow_le_pow_left₀ (reject_bounds _).1
    (le_sub_comm.mp (pass_lower p K hpass)) n

end

end LeanVM.Privacy
