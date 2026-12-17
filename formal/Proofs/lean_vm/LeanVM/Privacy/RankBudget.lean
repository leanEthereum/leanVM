module

public import LeanVM.Privacy.Subsets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Averaging reciprocal polar ranks over the good draws

The count in `doc/zk/recursion/cut.md` supplies expected numbers of masks up to
each rank. The bound of `doc/zk/recursion/fresh.md` keeps the indicator of the
good draws inside these expectations. The rank counts are premises, and no
independence between the mask groups or the additional tests is required.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {Ω T J Z : Type*} [Fintype Ω]

/-- At ranks through `N` use the cumulative count at each rank. Above `N` use the
total number of masks. The inequality holds even when there are no masks. -/
private theorem rank_sum_count (T₀ : Finset T) (r : T → ℕ) (N : ℕ) :
    ∑ t ∈ T₀, ((2 : ℝ) ^ r t)⁻¹ ≤
      (∑ u ∈ Finset.range (N + 1), ((T₀.filter fun t ↦ r t ≤ u).card : ℝ) *
        ((2 : ℝ) ^ u)⁻¹) + (T₀.card : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by
  let f (t : T) (u : ℕ) := if r t ≤ u then ((2 : ℝ) ^ u)⁻¹ else 0
  have hf (t : T) (u : ℕ) : 0 ≤ f t u := by unfold f; split <;> positivity
  have h (t : T) : ((2 : ℝ) ^ r t)⁻¹ ≤
      (∑ u ∈ Finset.range (N + 1), f t u) + ((2 : ℝ) ^ N)⁻¹ := by
    by_cases ht : r t ≤ N
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hs := Finset.single_le_sum (f := f t) (fun u _ ↦ hf t u)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      simpa only [f, le_refl, ↓reduceIte] using hs
    · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun u _ ↦ hf t u)
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_of_not_ge ht)))
  refine (Finset.sum_le_sum (s := T₀) (fun t _ ↦ h t)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Average over any finite tape law, taking an empty mask set on excluded draws.
A common bound `δ * 2 ^ u` on the expected cumulative counts through `b + d`,
and at most `2 ^ b` masks, give the finite rank sum with tail `2 ^ (-d)`. -/
theorem mean_rank_sum (p : Law Ω) (T₀ : Ω → Finset T) (r : Ω → T → ℕ)
    {b d : ℕ} {δ : ℝ} (ht : ∀ w, (T₀ w).card ≤ 2 ^ b)
    (hc : ∀ u ≤ b + d, mean p (fun w ↦ (((T₀ w).filter fun t ↦ r w t ≤ u).card : ℝ)) ≤
      δ * 2 ^ u) :
    mean p (fun w ↦ ∑ t ∈ T₀ w, ((2 : ℝ) ^ r w t)⁻¹) ≤
      ((b + d + 1 : ℕ) : ℝ) * δ + ((2 : ℝ) ^ d)⁻¹ := by
  let N := b + d
  have he (w : Ω) : ((T₀ w).card : ℝ) * ((2 : ℝ) ^ N)⁻¹ ≤ ((2 : ℝ) ^ d)⁻¹ := by
    have hb : ((T₀ w).card : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast ht w
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((2 : ℝ) ^ N)⁻¹)).trans_eq ?_
    rw [show N = b + d from rfl, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  have hu (u : ℕ) (h : u ∈ Finset.range (N + 1)) :
      ∑ w, p.mass w * ((((T₀ w).filter fun t ↦ r w t ≤ u).card : ℝ) * ((2 : ℝ) ^ u)⁻¹) ≤
        δ := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hc u (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
      (by positivity : 0 ≤ ((2 : ℝ) ^ u)⁻¹)).trans_eq ?_
    rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  unfold mean
  refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
    ((rank_sum_count (T₀ w) (r w) N).trans (add_le_add le_rfl (he w))) (p.nonneg w)).trans ?_
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_mul, p.total, one_mul]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_sum hu).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

/-- Bit budget for the twelve labels, with 32 product coefficients, two endpoints
on each of seventeen splits and at most eleven final functions per label. -/
def cutBits : ℕ := 192 * 12 * (32 + 2 * 17 + 11)

/-- One uncharged term and 1152 positive price totals per support class,
with the margins of `doc/zk/recursion/cut.md`. -/
def classMargin : ℝ := ((2 : ℝ) ^ 470)⁻¹ + 1152 * ((2 : ℝ) ^ 410)⁻¹

/-- The count in `doc/zk/recursion/cut.md` has at most 91 support classes. -/
def cutMargin : ℝ := 91 * classMargin

/-- The numerical margin including the high-rank tail. -/
theorem cut_margin_le :
    ((cutBits + 450 + 1 : ℕ) : ℝ) * cutMargin + ((2 : ℝ) ^ 450)⁻¹ < ((2 : ℝ) ^ 360)⁻¹ := by
  have scale (n : ℕ) : ((2 : ℝ) ^ (360 + n))⁻¹ =
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ 360)⁻¹ := by rw [pow_add, mul_inv_rev]
  rw [cutMargin, classMargin, scale 110, scale 50, scale 90, ← mul_assoc 1152, ← add_mul,
    ← mul_assoc 91, ← mul_assoc, ← add_mul]
  exact mul_lt_of_lt_one_left (by positivity) (by norm_num [cutBits])

/-- Given the expected cumulative rank counts for one group, the mean sum of
reciprocal image sizes is below `2 ^ (-360)`. -/
theorem cut_rank_sum (p : Law Ω) (T₀ : Ω → Finset T) (r : Ω → T → ℕ)
    (ht : ∀ w, (T₀ w).card ≤ 2 ^ cutBits)
    (hc : ∀ u ≤ cutBits + 450,
      mean p (fun w ↦ (((T₀ w).filter fun t ↦ r w t ≤ u).card : ℝ)) ≤ cutMargin * 2 ^ u) :
    mean p (fun w ↦ ∑ t ∈ T₀ w, ((2 : ℝ) ^ r w t)⁻¹) < ((2 : ℝ) ^ 360)⁻¹ :=
  (mean_rank_sum p T₀ r (d := 450) ht hc).trans_lt cut_margin_le

/-- The mean of a square root is at most the square root of the mean. -/
theorem mean_sqrt_le (p : Law Ω) (v : Ω → ℝ) (hv : ∀ w, 0 ≤ v w) :
    mean p (fun w ↦ Real.sqrt (v w)) ≤ Real.sqrt (mean p v) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w ↦ Real.sqrt (p.mass w)) (fun w ↦ Real.sqrt (p.mass w) * Real.sqrt (v w))
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (p.nonneg _), Real.sq_sqrt (hv _),
    p.total, one_mul] at h
  exact h

/-- If the pointwise comparison costs half the sum of square roots, the mean
distance on a given event costs at most half the sum of the square roots of
the means on that event. All means include the probability of the event. -/
theorem mean_tv_energy [Fintype Z] [Fintype J] (p : Law Ω) (good : Ω → Prop)
    [DecidablePred good] (r s : Ω → Law Z) (E : Ω → J → ℝ)
    (hE : ∀ w, good w → ∀ j, 0 ≤ E w j)
    (htv : ∀ w, good w → 2 * tv (r w) (s w) ≤ ∑ j, Real.sqrt (E w j)) :
    2 * mean p (fun w ↦ if good w then tv (r w) (s w) else 0) ≤
      ∑ j, Real.sqrt (mean p fun w ↦ if good w then E w j else 0) := by
  have h (w : Ω) : 2 * (if good w then tv (r w) (s w) else 0) ≤
      ∑ j, Real.sqrt (if good w then E w j else 0) := by
    by_cases hw : good w
    · simpa only [ite_eq_left hw] using htv w hw
    · simp [hw]
  rw [mean, Finset.mul_sum]
  refine le_trans (b := ∑ w, p.mass w * ∑ j, Real.sqrt (if good w then E w j else 0))
    (Finset.sum_le_sum fun w _ ↦ ?_) ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h w) (p.nonneg w)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ mean_sqrt_le p _ fun w ↦ ?_
  split
  · exact hE w ‹good w› j
  · exact le_rfl

/-- The good draws contribute at most `2 ^ (-169)` for at most 4096 groups, each
with expected inverse rank sum at most `2 ^ (-360)` on those draws. -/
theorem fresh_tv [Fintype Z] [Fintype J] (p : Law Ω) (good : Ω → Prop)
    [DecidablePred good] (r s : Ω → Law Z) (E : Ω → J → ℝ)
    (hE : ∀ w, good w → ∀ j, 0 ≤ E w j)
    (htv : ∀ w, good w → 2 * tv (r w) (s w) ≤ ∑ j, Real.sqrt (E w j))
    (hj : Fintype.card J ≤ 2 ^ 12)
    (hc : ∀ j, mean p (fun w ↦ if good w then E w j else 0) ≤ ((2 : ℝ) ^ 360)⁻¹) :
    mean p (fun w ↦ if good w then tv (r w) (s w) else 0) ≤ ((2 : ℝ) ^ 169)⁻¹ := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine (mean_tv_energy p good r s E hE htv).trans ?_
  have h (j : J) : Real.sqrt (mean p fun w ↦ if good w then E w j else 0) ≤
      ((2 : ℝ) ^ 180)⁻¹ := by
    rw [Real.sqrt_le_iff, inv_pow, ← pow_mul]
    exact ⟨by positivity, hc j⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card J : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by norm_num)

/-- With one disclosure the total inverse rank sum is charged under a single
square root. A mean sum at most `2 ^ (-360)` gives weighted distance at most
`2 ^ (-181)`, with no loss for the probability of the good event. -/
theorem mean_tv_fourier {X C Y : Type*} [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    [AddCommGroup C] [Module 𝔽 C] [Fintype C] [DecidableEq C]
    [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y] [DecidableEq Y]
    (p : Law Ω) (good : Ω → Prop) [DecidablePred good]
    (m : Ω → X →ₗ[𝔽] C) (q : Ω → X → Y) (B : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (hq : ∀ w, good w → IsPolar (q w) (B w))
    (he : mean p (fun w ↦ if good w then
      ∑ t ∈ (masks Y).erase 0, ((2 : ℝ) ^ polarRank (m w) (B w) t)⁻¹
      else 0) ≤ ((2 : ℝ) ^ 360)⁻¹) :
    mean p (fun w ↦ if good w then tv (sample (fun x ↦ (m w x, q w x)))
      (joint (sample (m w)) (fun _ ↦ uniform Y)) else 0) ≤ ((2 : ℝ) ^ 181)⁻¹ := by
  let E (w : Ω) := if good w then
      ∑ t ∈ (masks Y).erase 0, ((2 : ℝ) ^ polarRank (m w) (B w) t)⁻¹
    else 0
  have hn (w : Ω) : 0 ≤ E w := by
    unfold E
    split
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · exact le_rfl
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine le_trans (b := mean p fun w ↦ Real.sqrt (E w)) ?_ ?_
  · rw [mean, mean, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg w)
    by_cases hw : good w
    · simp only [E, ite_eq_left hw]
      exact Real.le_sqrt_of_sq_le (tv_fourier (m w) (hq w hw))
    · simp [hw, E]
  refine (mean_sqrt_le p E hn).trans ?_
  rw [Real.sqrt_le_iff, mul_pow, inv_pow, ← pow_mul]
  refine ⟨by positivity, he.trans_eq ?_⟩
  rw [show 181 * 2 = 2 + 360 from rfl, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

end

end LeanVM.Privacy
