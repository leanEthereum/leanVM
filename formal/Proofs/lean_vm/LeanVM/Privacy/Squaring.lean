module

public import LeanVM.Privacy.Reduction
import Mathlib.Algebra.Group.Units.Equiv

/-!
# A single failure bound for a sequence of random multipliers

At one step replace the score at each coefficient by its product with the score at
a random translate. The translating element is common to the whole coefficient group.
The conditional expectation of the new mean is the square of the current mean.
Square the threshold at each step. A backward induction bounds the chance of reaching
it at any stage, including the first. This is the stopping estimate in the note on
fresh calls, for both the public weights and the products over groups of packs.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

/-- Add one coordinate with multiplier `r` to every coefficient test. -/
def extendScores (f : G → ℝ) (r a : G) : ℝ := f a * f (a * r)

/-- Averaging over the next common multiplier squares the mean. -/
theorem mean_extendScores (f : G → ℝ) :
    mean (uniform G) (fun r ↦ mean (uniform G) (extendScores f r)) =
      mean (uniform G) f * mean (uniform G) f := by
  have shift (a : G) : ∑ r, f (a * r) = ∑ r, f r := Equiv.sum_comp (Equiv.mulLeft a) f
  simp only [mean, uniform, extendScores, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, shift, ← Finset.sum_mul, mul_assoc]
  rw [mul_left_comm ((Fintype.card G : ℝ)⁻¹) (∑ a, f a)]

/-- Probability of reaching the threshold now or within `n` independent extensions. -/
def reaches : ℕ → ℝ → (G → ℝ) → ℝ
  | 0, b, f => if b ≤ mean (uniform G) f then 1 else 0
  | n + 1, b, f =>
    if b ≤ mean (uniform G) f then 1
    else mean (uniform G) fun r ↦ reaches n (b*b) (extendScores f r)

/-- A nonnegative family starts with a nonnegative mean. -/
private theorem mean_nonneg {f : G → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ mean (uniform G) f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ((uniform G).nonneg a) (hf a)

/-- At most the original mean divided by the initial threshold is lost over all stages. -/
theorem reaches_mul_le (n : ℕ) {b : ℝ} (hb : 0 < b) {f : G → ℝ}
    (hf : ∀ a, 0 ≤ f a) : reaches n b f * b ≤ mean (uniform G) f := by
  induction n generalizing f b with
  | zero =>
    rw [reaches]
    split
    · next h => rwa [one_mul]
    · rw [zero_mul]
      exact mean_nonneg hf
  | succ n ih =>
    rw [reaches]
    split
    · next h => rwa [one_mul]
    · next h =>
      refine le_of_mul_le_mul_right ?_ hb
      rw [mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_not_ge h) (mean_nonneg hf))
      rw [← mean_extendScores]
      unfold mean
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (ih (mul_pos hb hb) (f := extendScores f r) fun a ↦ mul_nonneg (hf a) (hf (a * r)))
        ((uniform G).nonneg r)

/-- A random initial family requires only one expectation bound before all the extensions. -/
theorem mean_reaches_le {X : Type*} [Fintype X] (p : Law X) (f : X → G → ℝ)
    {b ε : ℝ} (hb : 0 < b) (hf : ∀ x a, 0 ≤ f x a)
    (h : mean p (fun x ↦ mean (uniform G) (f x)) ≤ ε * b) (n : ℕ) :
    mean p (fun x ↦ reaches n b (f x)) ≤ ε := by
  refine le_of_mul_le_mul_right (le_trans ?_ h) hb
  unfold mean
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (reaches_mul_le n hb (hf x)) (p.nonneg x)

end

end LeanVM.Privacy
