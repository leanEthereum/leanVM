module

public import LeanVM.Privacy.Reduction
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring

/-!
# Quadratic tests after a linear disclosure

Use two copies of a uniform input with the same disclosure. Their difference lies in
the kernel, while the first copy still ranges over the whole input group. This gives
the asymmetric polar estimate for the switch bits in the batch calculation.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {X C Y T : Type*}

/-- The sign of the first difference in direction `h` of a Boolean phase `f`. -/
def diffSign [Add X] (f : X → ℝ) (h x : X) : ℝ := f x * f (x + h)

/-- A sign whose every first difference is a sign times a character. -/
structure QuadraticSign [AddGroup X] (f : X → ℝ) : Prop where
  /-- Each value is one or minus one. -/
  sign : ∀ x, f x * f x = 1
  /-- The factor introduced by translation depends on the shift and direction only. -/
  affine : ∀ h x y, diffSign f h (x + y) =
    diffSign f h x * (diffSign f h 0 * diffSign f h y)

/-- Directions preserving the linear disclosure and giving a constant first difference. -/
def flat [AddGroup X] (m : X → C) (f : X → ℝ) (h : X) : Prop :=
  m h = m 0 ∧ ∀ x, diffSign f h x = diffSign f h 0

/-- The number of such directions, the kernel size used in the polar estimate. -/
def flatCount [Fintype X] [AddGroup X] (m : X → C) (f : X → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (flat m f)).card

/-- A sum over equal disclosures can be indexed by an unrestricted input and a shift. -/
theorem shift_pairs [Fintype X] [AddGroup X] [DecidableEq C]
    (m : X → C) (hm : ∀ x h, m x = m (x + h) ↔ m h = m 0) (f : X → ℝ) :
    (∑ x, ∑ y, if m x = m y then f x * f y else 0) =
      ∑ h, if m h = m 0 then ∑ x, diffSign f h x else 0 := by
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm (f := fun h x ↦ if m h = m 0 then diffSign f h x else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ ?_
  intro y
  obtain ⟨h, rfl⟩ := (Equiv.addLeft x).surjective y
  rw [Equiv.symm_apply_apply]
  change (if m x = m (x + h) then f x * f (x + h) else 0) = _
  simp only [hm x h, diffSign]

/-- Outside the radical a translation changes the sign of the sum. -/
theorem diffSign_cancel [Fintype X] [AddGroup X] {f : X → ℝ} (hf : QuadraticSign f)
    {h : X} (hn : ¬∀ x, diffSign f h x = diffSign f h 0) :
    (∑ x, diffSign f h x) = 0 := by
  obtain ⟨y, hy⟩ := not_forall.mp hn
  have hsq : diffSign f h 0 * diffSign f h 0 = 1 := by
    unfold diffSign
    rw [mul_mul_mul_comm, hf.sign, hf.sign, one_mul]
  have hne : diffSign f h 0 * diffSign f h y ≠ 1 := by
    intro he
    apply hy
    calc
      _ = diffSign f h 0 * (diffSign f h 0 * diffSign f h y) := by
        rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [he, mul_one]
  have heq : (∑ x, diffSign f h x) * (diffSign f h 0 * diffSign f h y) =
      (∑ x, diffSign f h x) * 1 := by
    rw [Finset.sum_mul, mul_one]
    exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ (hf.affine h x y).symm
  by_contra hs
  exact hne (mul_left_cancel₀ hs heq)

/-- Only directions in the first kernel are charged. The other argument is unrestricted. -/
theorem polar_sum [Fintype X] [AddGroup X] [DecidableEq C]
    (m : X → C) (hm : ∀ x h, m x = m (x + h) ↔ m h = m 0)
    {f : X → ℝ} (hf : QuadraticSign f) :
    (∑ x, ∑ y, if m x = m y then f x * f y else 0) ≤
      (Fintype.card X : ℝ) * flatCount m f := by
  classical
  rw [shift_pairs m hm, mul_comm]
  unfold flatCount
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hd : m h = m 0
  · by_cases hc : ∀ x, diffSign f h x = diffSign f h 0
    · rw [ite_eq_left hd, ite_eq_left (show flat m f h from ⟨hd, hc⟩)]
      calc
        _ ≤ ∑ _ : X, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hsq : diffSign f h x ^ 2 = 1 := by
            unfold diffSign
            rw [sq, mul_mul_mul_comm, hf.sign, hf.sign, mul_one]
          exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp hsq.le)
        _ = _ := by simp
    · simp [flat, hd, hc, diffSign_cancel hf hc]
  · simp [flat, hd]

end

end LeanVM.Privacy
