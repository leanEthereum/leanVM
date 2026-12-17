module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Statistical distance through a chain of wrappers

Finite laws can include a proof, the public outputs and any state carried to the next run.
The contraction estimate uses the largest distance between two rows of the transition
kernel. It applies to fresh coins conditional on the state. It gives no simulator by itself.

The estimates use total variation, half the sum of the absolute differences of the masses.
The accompanying note on random hints gives the application to recursive verification.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A finite probability law, written as its mass function. -/
structure Law (X : Type*) [Fintype X] where
  /-- The mass of one outcome. -/
  mass : X → ℝ
  /-- Each outcome has nonnegative mass. -/
  nonneg : ∀ x, 0 ≤ mass x
  /-- The total mass is one. -/
  total : ∑ x, mass x = 1

/-- Total variation of two laws on the same finite set. -/
def tv (p q : Law X) : ℝ := (∑ x, |p.mass x - q.mass x|) / 2

/-- The expectation of a real test. -/
def mean (p : Law X) (f : X → ℝ) : ℝ := ∑ x, p.mass x * f x

/-- Applying a kernel means drawing the output from the row indexed by the sampled input. -/
def step (p : Law X) (K : X → Law Y) : Law Y where
  mass y := ∑ x, p.mass x * (K x).mass y
  nonneg y := Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) ((K x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

/-- A fixed input, with no randomness. -/
def fixed [DecidableEq X] (x : X) : Law X where
  mass y := if x = y then 1 else 0
  nonneg y := by split <;> simp
  total := by simp

/-- A test that always outputs a probability has its mean in the same interval. -/
theorem mean_bounds (p : Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ mean p f ∧ mean p f ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg x) (hf x).1, ?_⟩
  calc
    _ ≤ ∑ x, p.mass x := Finset.sum_le_sum fun x _ ↦
      mul_le_of_le_one_right (p.nonneg x) (hf x).2
    _ = 1 := p.total

/-- A test attaining the distance accepts exactly where the first law has more mass. -/
def best (p q : Law X) (x : X) : ℝ := if q.mass x < p.mass x then 1 else 0

/-- The test comparing masses takes values in the unit interval. -/
theorem best_bounds (p q : Law X) (x : X) : 0 ≤ best p q x ∧ best p q x ≤ 1 := by
  unfold best
  split <;> simp

/-- The difference of the acceptance probabilities of the best test is total variation. -/
theorem tv_eq_best (p q : Law X) :
    tv p q = mean p (best p q) - mean q (best p q) := by
  have h : ∑ x, |p.mass x - q.mass x| =
      ∑ x, (2 * (p.mass x * best p q x - q.mass x * best p q x) -
        (p.mass x - q.mass x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold best
    split
    · next h => rw [abs_of_pos (sub_pos.mpr h)]; ring
    · next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]; ring
  unfold tv mean
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, p.total, q.total]
  ring

/-- The advantage of a test taking values in the unit interval is at most total variation. -/
theorem mean_sub_le_tv (p q : Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    mean p f - mean q f ≤ tv p q := by
  rw [tv_eq_best]
  unfold mean
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← sub_mul, ← sub_mul]
  unfold best
  split
  · next h => exact mul_le_mul_of_nonneg_left (hf x).2 (sub_nonneg.mpr h.le)
  · next h => exact mul_le_mul_of_nonpos_left (hf x).1 (sub_nonpos.mpr (le_of_not_gt h))

/-- Any two probability laws have distance at most one. -/
theorem tv_le_one (p q : Law X) : tv p q ≤ 1 := by
  rw [tv_eq_best]
  exact sub_le_self _ (mean_bounds q (best_bounds p q)).1 |>.trans
    (mean_bounds p (best_bounds p q)).2

/-- The distance is nonnegative. -/
theorem tv_nonneg (p q : Law X) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

/-- Exposing a deterministic field with different values forces distance one. -/
theorem tv_of_visible {p q : Law X} {Z : Type*} (read : X → Z)
    {a b : Z} (hab : a ≠ b)
    (hp : ∀ x, p.mass x ≠ 0 → read x = a)
    (hq : ∀ x, q.mass x ≠ 0 → read x = b) : tv p q = 1 := by
  classical
  let f (x : X) : ℝ := if read x = a then 1 else 0
  have h₁ : mean p f = 1 := by
    rw [← p.total]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : p.mass x = 0
    · rw [h, zero_mul]
    · simp [f, hp x h]
  have h₂ : mean q f = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h : q.mass x = 0
    · rw [h, zero_mul]
    · simp [f, hq x h, hab.symm]
  have h := mean_sub_le_tv p q (f := f) (by intro x; unfold f; split <;> simp)
  rw [h₁, h₂, sub_zero] at h
  exact le_antisymm (tv_le_one p q) h

/-- Tests with oscillation at most `d` gain at most `d` times total variation. -/
theorem mean_sub_le_of_range (p q : Law X) {f : X → ℝ} {d : ℝ}
    (hf : ∀ x y, f x - f y ≤ d) : mean p f - mean q f ≤ d * tv p q := by
  have hne : (Finset.univ : Finset X).Nonempty := by
    by_contra h
    have h' := p.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at h'
    exact zero_ne_one h'
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f hne
  have adjust (r : Law X) :
      mean r f = (∑ x, r.mass x * (f x - f a)) + f a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, r.total, one_mul,
      sub_add_cancel, mean]
  rw [adjust p, adjust q, add_sub_add_right_eq_sub, tv_eq_best]
  unfold mean
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← sub_mul, ← sub_mul, mul_left_comm]
  unfold best
  split
  · next h =>
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hf x a) (sub_nonneg.mpr h.le)
  · next h =>
    rw [mul_zero]
    exact mul_le_mul_of_nonpos_left (sub_nonneg.mpr (ha x (Finset.mem_univ x)))
      (sub_nonpos.mpr (le_of_not_gt h))

/-- Testing a sampled output is testing the input with its conditional acceptance probability. -/
theorem mean_step (p : Law X) (K : X → Law Y) (f : Y → ℝ) :
    mean (step p K) f = mean p (fun x ↦ mean (K x) f) := by
  simp only [mean, step, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The Dobrushin contraction bound, for any two input laws and any uniform row bound. -/
theorem tv_step (p q : Law X) {K : X → Law Y} {η : ℝ}
    (h : ∀ x y, tv (K x) (K y) ≤ η) :
    tv (step p K) (step q K) ≤ η * tv p q := by
  rw [tv_eq_best, mean_step, mean_step]
  exact mean_sub_le_of_range p q fun x y ↦
    (mean_sub_le_tv (K x) (K y) (best_bounds _ _)).trans (h x y)

/-- Every common further computation preserves a distance bound. -/
theorem tv_postprocess (p q : Law X) (K : X → Law Y) :
    tv (step p K) (step q K) ≤ tv p q := by
  simpa only [one_mul] using tv_step p q (K := K) (fun x y ↦ tv_le_one (K x) (K y))

/-- Successive layers use fresh randomness given the current state. -/
def chain (K : ℕ → X → Law X) (p : Law X) : ℕ → Law X
  | 0 => p
  | n + 1 => step (chain K p n) (K n)

/-- A uniform pairwise bound at each layer gives its power after independent transitions. -/
theorem tv_chain (p q : Law X) {K : ℕ → X → Law X} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i x y, tv (K i x) (K i y) ≤ η) (k : ℕ) :
    tv (chain K p k) (chain K q k) ≤ η ^ k * tv p q := by
  induction k with
  | zero => simp only [chain, pow_zero, one_mul, le_refl]
  | succ n ih =>
    rw [chain, chain, pow_succ', mul_assoc]
    exact (tv_step _ _ (h n)).trans (mul_le_mul_of_nonneg_left ih hη)

end

end LeanVM.Privacy
