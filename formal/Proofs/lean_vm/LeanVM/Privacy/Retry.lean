module

public import LeanVM.Privacy.Reduction
import Mathlib.Tactic.Ring

/-!
# Repeating a trial with fresh independent coins

Model a failure to publish as `none`. Each trial returns either a view or that failure.
Two laws agreeing on the chance of rejection have a simple exact formula for the
distance after taking the first success up to a fixed cap. The laws may include the
public tape of the successful trial. Rejected tapes and timings are not disclosed.
The comparison with a shared native permutation requires a separate argument.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {X : Type*} [Fintype X]

/-- The probability that an attempted trial is followed by another, before the cap. -/
def reject (p : Law (Option X)) : ℝ := p.mass none

/-- The failure probability of a trial is between zero and one. -/
theorem reject_bounds (p : Law (Option X)) : 0 ≤ reject p ∧ reject p ≤ 1 := by
  have h := p.total
  rw [Fintype.sum_option] at h
  exact ⟨p.nonneg none, le_of_le_of_eq
    (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ p.nonneg (some x))) h⟩

/-- Expected number of trials at rejection probability `r` and a given cap. -/
def trials (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + r * trials r n

/-- An attempt followed by a fresh trial only upon failure, up to the given cap. -/
def retry [DecidableEq X] (p : Law (Option X)) : ℕ → Law (Option X)
  | 0 => fixed none
  | n + 1 => step p fun
    | none => retry p n
    | some x => fixed (some x)

/-- No success in any of the first `n` attempts. -/
theorem reject_retry [DecidableEq X] (p : Law (Option X)) (n : ℕ) :
    reject (retry p n) = reject p ^ n := by
  unfold reject
  induction n with
  | zero => simp [retry, fixed]
  | succ n ih =>
    rw [retry]
    simp only [step, Fintype.sum_option, fixed, reduceCtorEq, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, add_zero, ih, pow_succ']

/-- The mass at any success is scaled by the same factor. -/
theorem retry_some [DecidableEq X] (p : Law (Option X)) (x : X) (n : ℕ) :
    (retry p n).mass (some x) = trials (reject p) n * p.mass (some x) := by
  induction n with
  | zero => simp [retry, trials, fixed]
  | succ n ih =>
    rw [retry, trials]
    simp only [step, Fintype.sum_option, fixed, Option.some.injEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih]
    unfold reject
    ring

/-- The mean number of attempts is nonnegative and at most the cap. -/
theorem trials_bounds {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (n : ℕ) :
    0 ≤ trials r n ∧ trials r n ≤ n := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    rw [trials, Nat.cast_succ, add_comm]
    exact ⟨add_nonneg (mul_nonneg hr.1 ih.1) zero_le_one,
      add_le_add_left ((mul_le_of_le_one_left ih.1 hr.2).trans ih.2) 1⟩

/-- Single-trial success probability times expected attempts equals total success. -/
theorem trials_mul (r : ℝ) (n : ℕ) : trials r n * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    rw [trials, add_mul, mul_assoc, ih, pow_succ]
    ring

/-- Rejection costs at most the reciprocal of the single-trial success probability. -/
theorem trials_le_inv {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (n : ℕ) :
    trials r n ≤ (1-r)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hs), trials_mul]
  exact sub_le_self _ (pow_nonneg hr n)

/-- With common rejection probability, retries scale distance by the expected trial count. -/
theorem tv_retry [DecidableEq X] (p q : Law (Option X)) (h : reject p = reject q)
    (n : ℕ) : tv (retry p n) (retry q n) = trials (reject p) n * tv p q := by
  have h₀ := (trials_bounds (reject_bounds p) n).1
  unfold tv
  have mass (s : Law (Option X)) : s.mass none = reject s := rfl
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [retry_some, ← h, ← mul_sub, abs_mul, abs_of_nonneg h₀, ← Finset.mul_sum,
    mass, reject_retry, sub_self, abs_zero, zero_add, mul_div_assoc]

end

end LeanVM.Privacy
