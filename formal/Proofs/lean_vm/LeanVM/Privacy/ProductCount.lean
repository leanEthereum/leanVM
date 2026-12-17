module

public import LeanVM.Privacy.EndpointBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The product count from inverse rank moments

For each positive price total of `doc/zk/recursion/shared.md`, assume an
enumeration of product characters and an inverse rank estimate before the
576-bit correction. Count the low-rank characters by the better of the number
of codes and Markov's inequality, then add the one possible representative.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {Ω D : Type*} [Fintype Ω] {p : Law Ω}

/-- The graph count supplies one finite set of codes for each price total and
an uncorrected rank for each code on each draw. The bound on the inverse rank
moment is unconditional. The codes need not be disjoint across price totals. -/
structure ProductClasses (p : Law Ω) (D : Type*) where
  /-- The public enumeration at a given price. -/
  codes : Fin 1152 → Finset D
  /-- Rank before correcting the linear disclosure. -/
  rank : Ω → D → ℕ
  /-- Count of codes at the assigned price. -/
  card : ∀ j, (codes j).card ≤ 2 ^ productPrice j
  /-- Inverse rank moment, including the entire price and the additional saving. -/
  moment : ∀ j, ∀ x ∈ codes j, mean p (fun w ↦ ((2 : ℝ) ^ rank w x)⁻¹) ≤
    ((2 : ℝ) ^ (productPrice j + productSaving j))⁻¹

/-- Products whose uncorrected rank allows the left test to pass at `2 * v`. -/
def ProductClasses.low (G : ProductClasses p D) (v : ℕ) (w : Ω) (j : Fin 1152) : Finset D :=
  (G.codes j).filter fun x ↦ G.rank w x ≤ 2 * v + 576

/-- A possible representative counts only at sufficiently high thresholds. -/
def uncharged (v : ℕ) : ℕ := if 768 ≤ v then 1 else 0

/-- Upper bound for the size of a fiber in which all endpoint values are fixed. -/
def ProductClasses.allowance (G : ProductClasses p D) (v : ℕ) (w : Ω) : ℕ :=
  uncharged v + ∑ j, (G.low v w j).card

/-- The mean number passing a rank test never exceeds the entire code count. -/
private theorem ProductClasses.low_price (G : ProductClasses p D) (v : ℕ) (j : Fin 1152) :
    mean p (fun w ↦ ((G.low v w j).card : ℝ)) ≤ 2 ^ productPrice j := by
  have h (w : Ω) : ((G.low v w j).card : ℝ) ≤ 2 ^ productPrice j := by
    have hs : (G.low v w j).card ≤ (G.codes j).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hs.trans (G.card j)
  unfold mean
  refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (p.nonneg w)).trans_eq ?_
  rw [← Finset.sum_mul, p.total, one_mul]

/-- Summing moments over all the codes cancels the price. -/
private theorem ProductClasses.energy (G : ProductClasses p D) (j : Fin 1152) :
    mean p (fun w ↦ ∑ x ∈ G.codes j, ((2 : ℝ) ^ G.rank w x)⁻¹) ≤
      ((2 : ℝ) ^ productSaving j)⁻¹ := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (G.moment j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((G.codes j).card : ℝ) ≤ 2 ^ productPrice j := by exact_mod_cast G.card j
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Markov's inequality, retaining the 576 bits for the possible loss of rank
in the linear correction. -/
theorem ProductClasses.low_moment (G : ProductClasses p D) (v : ℕ) (j : Fin 1152) :
    mean p (fun w ↦ ((G.low v w j).card : ℝ)) ≤
      2 ^ (2 * v + 576) * ((2 : ℝ) ^ productSaving j)⁻¹ := by
  have h (w : Ω) : ((G.low v w j).card : ℝ) ≤ 2 ^ (2 * v + 576) *
      ∑ x ∈ G.codes j, ((2 : ℝ) ^ G.rank w x)⁻¹ := by
    calc
      _ = ∑ _ ∈ G.low v w j, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ G.low v w j, 2 ^ (2 * v + 576) * ((2 : ℝ) ^ G.rank w x)⁻¹ := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)
  unfold mean
  refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (p.nonneg w)).trans ?_
  simp only [mul_left_comm (p.mass _) ((2 : ℝ) ^ (2 * v + 576)), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (G.energy j) (by positivity)

/-- Whichever estimate is cheaper pays for the whole price class and the
endpoint and label budget at a given threshold. -/
theorem ProductClasses.low_bound (G : ProductClasses p D) {b : RankBand}
    (hb : b ∈ rankBands) {v : ℕ} (hlo : b.lo ≤ v) (hhi : v ≤ b.hi) (j : Fin 1152) :
    2 ^ b.bits * mean p (fun w ↦ ((G.low v w j).card : ℝ)) ≤ ((2 : ℝ) ^ 410)⁻¹ * 2 ^ v := by
  rcases productSaving_spec hb hlo hhi j with hp | hm
  · refine (mul_le_mul_of_nonneg_left (G.low_price v j)
      (by positivity : 0 ≤ (2 : ℝ) ^ b.bits)).trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hp
  refine (mul_le_mul_of_nonneg_left (G.low_moment v j)
    (by positivity : 0 ≤ (2 : ℝ) ^ b.bits)).trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add, ← pow_add]
  rw [show b.bits + (2 * v + 576) + 410 = v + (b.bits + v + 576 + 410) by omega]
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hm v)

/-- The representative and all 1152 price totals together fit one class margin.
All estimates are over the original tape law. -/
theorem ProductClasses.mean_allowance (G : ProductClasses p D) {b : RankBand}
    (hb : b ∈ rankBands) (hc : b.Valid) {v : ℕ} (hlo : b.lo ≤ v) (hhi : v ≤ b.hi) :
    2 ^ b.bits * mean p (fun w ↦ (G.allowance v w : ℝ)) ≤ classMargin * 2 ^ v := by
  have hu : (2 : ℝ) ^ b.bits * (uncharged v : ℝ) ≤ ((2 : ℝ) ^ 470)⁻¹ * 2 ^ v := by
    unfold uncharged
    split
    · rename_i hv
      have h := hc.2.1.resolve_left (not_lt.mpr (hv.trans hhi))
      rw [Nat.cast_one, mul_one, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (h.trans hlo)
    · rw [Nat.cast_zero, mul_zero]
      positivity
  have hsum : ∑ j, 2 ^ b.bits * mean p (fun w ↦ ((G.low v w j).card : ℝ)) ≤
      1152 * ((2 : ℝ) ^ 410)⁻¹ * 2 ^ v := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ G.low_bound hb hlo hhi j)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, mul_assoc]
  refine le_trans ?_ ((add_le_add hu hsum).trans_eq (by rw [classMargin, add_mul]))
  simp only [mean, allowance, Nat.cast_add, Nat.cast_sum, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, p.total, one_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

end

end LeanVM.Privacy
