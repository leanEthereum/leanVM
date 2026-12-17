module

public import LeanVM.Privacy.Contraction
public import Mathlib.Data.Fintype.BigOperators

/-!
# Reducing a view to its visible batch

The public tape and the measured batch must be compared jointly. Equal tape marginals
turn this distance into the mean of the conditional distances. For uniform hints there
is an exact expression in terms of the sizes of fibers.

The two comparisons with the rest of a view below take kernels as arguments. To use
them for leanVM one still needs the algebraic and oracle comparisons on paper.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {C X Y R : Type*} [Fintype C] [Fintype X] [Fintype Y] [Fintype R]

/-- The tape is drawn once and recorded along with the result of its experiment. -/
def joint (p : Law C) (K : C → Law X) : Law (C × X) where
  mass z := p.mass z.1 * (K z.1).mass z.2
  nonneg z := mul_nonneg (p.nonneg z.1) ((K z.1).nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]

/-- Revealing the tape makes the distance exactly the average of the distances on it. -/
theorem tv_joint (p : Law C) (K L : C → Law X) :
    tv (joint p K) (joint p L) = mean p (fun c ↦ tv (K c) (L c)) := by
  unfold tv mean
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [joint, ← mul_sub, abs_mul, abs_of_nonneg (p.nonneg c), ← Finset.mul_sum,
    div_eq_mul_inv, mul_assoc]

/-- The triangular inequality for three laws on one alphabet. -/
theorem tv_triangle (p q r : Law X) : tv p r ≤ tv p q + tv q r := by
  rw [tv_eq_best p r, ← sub_add_sub_cancel _ (mean q (best p r))]
  exact add_le_add (mean_sub_le_tv p q (best_bounds p r))
    (mean_sub_le_tv q r (best_bounds p r))

/-- Simulate the measured data publicly, then use a common completion of the view. -/
theorem tv_completion (p : Law C) (K L : C → Law X) (complete : C × X → Law Y)
    (real sim : Law Y) {a b ε : ℝ}
    (h₁ : tv real (step (joint p K) complete) ≤ a)
    (h₂ : tv (step (joint p L) complete) sim ≤ b)
    (h : mean p (fun c ↦ tv (K c) (L c)) ≤ ε) : tv real sim ≤ a + (ε + b) := by
  have h₃ := tv_postprocess (joint p K) (joint p L) complete
  rw [tv_joint] at h₃
  exact (tv_triangle real _ sim).trans (add_le_add h₁
    ((tv_triangle _ _ sim).trans (add_le_add (h₃.trans h) h₂)))

/-- Any public readout of the view also gives a lower bound on its distance. -/
theorem tv_readout (p : Law C) (K L : C → Law X) (read : Y → Law (C × X))
    (real sim : Law Y) (h₁ : step real read = joint p K)
    (h₂ : step sim read = joint p L) :
    mean p (fun c ↦ tv (K c) (L c)) ≤ tv real sim := by
  have h := tv_postprocess real sim read
  rwa [h₁, h₂, tv_joint] at h

/-- The number of hint strings producing one value at a fixed tape. -/
def fiberSize [DecidableEq X] (f : R → X) (x : X) : ℕ :=
  (Finset.univ.filter fun r ↦ f r = x).card

/-- One uniform draw from a nonempty finite space. -/
def uniform (R : Type*) [Fintype R] [Nonempty R] : Law R where
  mass _ := (Fintype.card R : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

/-- A deterministic measurement of a uniform hint string. -/
def sample [DecidableEq X] [Nonempty R] (f : R → X) : Law X :=
  step (uniform R) (fun r ↦ fixed (f r))

/-- All preimages have the same mass, including those of the dummy reference. -/
theorem sample_mass [DecidableEq X] [Nonempty R] (f : R → X) (x : X) :
    (sample f).mass x = (Fintype.card R : ℝ)⁻¹ * fiberSize f x := by
  classical
  simp only [sample, step, uniform, fixed, ← Finset.mul_sum, fiberSize,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The visible batch comparison is a count of hint strings for each output and tape. -/
theorem tv_fibers [DecidableEq X] [Nonempty R] (p : Law C) (f g : C → R → X) :
    tv (joint p (fun c ↦ sample (f c))) (joint p (fun c ↦ sample (g c))) =
      mean p (fun c ↦ (Fintype.card R : ℝ)⁻¹ *
        (∑ x, |(fiberSize (f c) x : ℝ) - fiberSize (g c) x|) / 2) := by
  rw [tv_joint]
  have hn : 0 ≤ (Fintype.card R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [tv, sample_mass, ← mul_sub, abs_mul, abs_of_nonneg hn, ← Finset.mul_sum]

end

end LeanVM.Privacy
