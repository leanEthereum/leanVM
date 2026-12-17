module

public import LeanVM.Privacy.Selector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two choices of a private sampler

For the fast branch a proof of a distance bound is only needed above a fixed
pass frequency. On the slow branch it is needed without that premise. The same
mixture argument applies to the view in a simulation and to a failure bit.

The selector can stop drawing a list early on a shortfall of raw indices. In
that case it uses the slow branch. The formula for the bound on mean attempts
includes the probability of this extra event. See `doc/zk/recursion/light.md`.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

/-- Mixture of a fast and slow law with a private choice made before either run. -/
theorem route_bound {X : Type*} [Fintype X] (choice : Law Bool) (P Q : Bool → Law X)
    {e b : ℝ} (hs : tv (P false) (Q false) ≤ e)
    (hf : tv (P true) (Q true) ≤ e ∨ choice.mass true ≤ b) (hb : 0 ≤ b) :
    tv (step choice P) (step choice Q) ≤ e + b := by
  apply le_trans (tv_mixture choice P Q)
  rw [mean, Fintype.sum_bool]
  have ht := choice.total
  rw [Fintype.sum_bool] at ht
  have total : choice.mass true * e + choice.mass false * e = e := by
    rw [← add_mul, ht, one_mul]
  have slow := mul_le_mul_of_nonneg_left hs (choice.nonneg false)
  rcases hf with good | rare
  · have fast := mul_le_mul_of_nonneg_left good (choice.nonneg true)
    exact (add_le_add fast slow).trans (total.le.trans (le_add_of_nonneg_right hb))
  · have fast := mul_le_mul_of_nonneg_left (tv_le_one (P true) (Q true)) (choice.nonneg true)
    have he := (tv_nonneg (P false) (Q false)).trans hs
    have cap := mul_nonneg (choice.nonneg true) he
    linarith only [fast, slow, cap, total, rare]

/-- No lower bound on rank frequency is needed for the mixture's distance. -/
theorem private_choice {X : Type*} [Fintype X] (test choice : Law Bool)
    (P Q : Bool → Law X) {e : ℝ}
    (hc : choice.mass true ≤
      mean (outcomes 1024 test) (fun x ↦ if 64 ≤ passes x then 1 else 0))
    (hs : tv (P false) (Q false) ≤ e)
    (hf : 1 / 400000 ≤ test.mass true → tv (P true) (Q true) ≤ e) :
    tv (step choice P) (step choice Q) ≤ e + (1 / 2 : ℝ) ^ 512 := by
  apply route_bound choice P Q hs _ (by positivity)
  rcases le_total (1 / 400000) (test.mass true) with h | h
  · exact Or.inl (hf h)
  · exact Or.inr (hc.trans (rare_fast test h))

/-- The contribution from the slow cap is small when half the rank tests pass. -/
theorem slow_cap (test choice : Law Bool) (hp : 1 / 2 ≤ test.mass true)
    (hc : choice.mass false ≤
      mean (outcomes 1024 test) (fun x ↦ if passes x < 64 then 1 else 0) +
        (1 / 2 : ℝ) ^ 1734) :
    choice.mass false * 2 ^ 480 ≤ (1 / 2 : ℝ) ^ 190 + (1 / 2 : ℝ) ^ 1254 := by
  have hu := hc.trans (add_le_add_left (rare_slow test hp) _)
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 2 ^ 480))
  rw [add_mul, show 670 = 190 + 480 from rfl, show 1734 = 1254 + 480 from rfl,
    pow_add, pow_add, mul_assoc, mul_assoc, ← mul_pow]
  norm_num

end

end LeanVM.Privacy
