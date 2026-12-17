module

public import LeanVM.Privacy.Polar
import Mathlib.Tactic.Ring

/-!
# Distance from uniform after revealing a linear measurement

For uniform switch bits reveal a linear value and quadratic values. Compare this to
keeping the linear value and drawing the other values uniformly and independently.
Only nonconstant output characters are needed. We state their orthogonality identity
explicitly, so that the estimate applies with any indexing of the characters.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {X C Y T : Type*}

/-- Cauchy-Schwarz on the mass difference of two finite laws. -/
theorem tv_sq_bound [Fintype Y] (p q : Law Y) :
    (2 * tv p q) ^ 2 ≤ (Fintype.card Y : ℝ) * ∑ y, (p.mass y - q.mass y) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Y ↦ (1 : ℝ)) (fun y ↦ |p.mass y - q.mass y|)
  rw [tv, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using h

variable [DecidableEq C] [Fintype Y] [DecidableEq Y]

/-- At one fixed input, compare the actual outcome to refreshing the second coordinate. -/
def centered (m : X → C) (q : X → Y) (x : X) (z : C × Y) : ℝ :=
  if m x = z.1 then (if q x = z.2 then 1 else 0) - (Fintype.card Y : ℝ)⁻¹ else 0

variable [Fintype C] [Nonempty Y]

/-- Inner product of the discrepancies from two inputs. -/
theorem centered_inner (m : X → C) (q : X → Y) (x y : X) :
    (Fintype.card Y : ℝ) * (∑ z, centered m q x z * centered m q y z) =
      if m x = m y then (if q x = q y then (Fintype.card Y : ℝ) else 0) - 1
      else 0 := by
  have hn : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  by_cases h : m x = m y
  · simp only [centered, h, ↓reduceIte, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul, zero_mul,
      mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn]
    split <;> ring
  · rw [ite_eq_right h]
    have hzero : ∀ z : C × Y, centered m q x z * centered m q y z = 0 := by
      intro z
      by_cases hz : m x = z.1
      · simp [centered, show m y ≠ z.1 from fun e ↦ h (hz.trans e.symm)]
      · simp [centered, hz]
    simp only [hzero, Finset.sum_const_zero, mul_zero]

variable [Fintype X]

/-- The average discrepancy is the joint mass minus its resampling reference. -/
theorem centered_mass [Nonempty X] (m : X → C) (q : X → Y) (z : C × Y) :
    (sample (fun x ↦ (m x, q x))).mass z -
      (joint (sample m) (fun _ ↦ uniform Y)).mass z =
        (Fintype.card X : ℝ)⁻¹ * ∑ x, centered m q x z := by
  simp only [sample, step, uniform, fixed, joint, Finset.sum_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨c, y⟩ := z
  by_cases h : m x = c <;> simp [centered, h, mul_sub]

/-- Expand the square using all pairs, then perform the sum over the output. -/
theorem centered_square (m : X → C) (q : X → Y) :
    (Fintype.card Y : ℝ) * (∑ z, (∑ x, centered m q x z) ^ 2) =
      ∑ x, ∑ y, if m x = m y then (if q x = q y then (Fintype.card Y : ℝ) else 0) - 1
        else 0 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum]
  simp only [mul_comm (centered m q y _)]
  exact centered_inner m q x y

variable [AddGroup X] [Fintype T]

/-- Orthogonality turns the squared discrepancy into a sum of polar estimates. -/
theorem centered_bound (m : X → C) (q : X → Y) (χ : T → Y → ℝ)
    (hm : ∀ x h, m x = m (x + h) ↔ m h = m 0)
    (hχ : ∀ a b, ∑ t, χ t a * χ t b =
      (if a = b then (Fintype.card Y : ℝ) else 0) - 1)
    (hq : ∀ t, QuadraticSign (χ t ∘ q)) :
    (Fintype.card Y : ℝ) * (∑ z, (∑ x, centered m q x z) ^ 2) ≤
      (Fintype.card X : ℝ) * ∑ t, (flatCount m (χ t ∘ q) : ℝ) := by
  rw [centered_square]
  simp only [← hχ, Finset.ite_sum_zero]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := T))]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ polar_sum m hm (hq t)

/-- The asymmetric polar bound for jointly revealing linear and quadratic data. -/
theorem tv_quadratic (m : X → C) (q : X → Y) (χ : T → Y → ℝ)
    (hm : ∀ x h, m x = m (x + h) ↔ m h = m 0)
    (hχ : ∀ a b, ∑ t, χ t a * χ t b =
      (if a = b then (Fintype.card Y : ℝ) else 0) - 1)
    (hq : ∀ t, QuadraticSign (χ t ∘ q)) :
    (2 * tv (sample (fun x ↦ (m x, q x))) (joint (sample m) (fun _ ↦ uniform Y))) ^ 2 ≤
      (Fintype.card C : ℝ) / Fintype.card X * ∑ t, (flatCount m (χ t ∘ q) : ℝ) := by
  refine (tv_sq_bound _ _).trans ?_
  simp only [centered_mass, mul_pow, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs := mul_le_mul_of_nonneg_left (centered_bound m q χ hm hχ hq)
    (show 0 ≤ (Fintype.card C : ℝ) * ((Fintype.card X : ℝ)⁻¹) ^ 2 from
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  convert hs using 1
  · ring
  · rw [div_eq_mul_inv, sq, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (Fintype.card X : ℝ),
      inv_mul_cancel₀ hn, mul_one]

end

end LeanVM.Privacy
