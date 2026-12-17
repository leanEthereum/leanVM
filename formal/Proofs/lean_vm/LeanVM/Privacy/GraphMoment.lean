module

public import LeanVM.Privacy.GraphPrices
public import LeanVM.Privacy.GraphTable
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product moments from bounds on the mean sign at a pack

The graph estimate in `doc/zk/recursion/shared.md` bounds the inverse rank
moment by a product of nonnegative factors, one per independent pack. Their
arithmetic means are bounded using the hit probabilities and sign weights.
This module takes those product and mean estimates as hypotheses, applies
AM-GM and converts the integer certificate to the required real inequality.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

/-- Largest mean factor allowed by a normalized weight `a`. -/
def signFactor (a : ℕ) : ℝ := (signNumerator a : ℝ) / 2 ^ 24

/-- With the indicated weight, twice the probability of a negative sign
subtracts at least `2 * (511 / 512) * a / 65536` from the mean. -/
theorem signFactor_eq {a : ℕ} (ha : 511 * a ≤ 2 ^ 24) :
    signFactor a = 1 - 2 * (511 / 512) * (a : ℝ) / 65536 := by
  rw [signFactor, signNumerator, Nat.cast_sub ha, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat]
  ring

/-- Sixteen copies of an integer power inequality for 4096 positions. -/
private theorem sign_power {n d : ℕ}
    (h : n ^ 4096 * 2 ^ ((d + 15) / 16) ≤ 2 ^ (48 * 4096)) :
    ((n : ℝ) / 2 ^ 48) ^ 65536 ≤ ((2 : ℝ) ^ d)⁻¹ := by
  have hu : ((n : ℝ) / 2 ^ 48) ^ 4096 ≤ ((2 : ℝ) ^ ((d + 15) / 16))⁻¹ := by
    rw [div_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_mul]
    exact_mod_cast h
  have h₁ := pow_le_pow_left₀ (by positivity) hu 16
  rw [← pow_mul, inv_pow, ← pow_mul] at h₁
  exact h₁.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- The checked powers bound the contribution of the two groups of packs. -/
theorem GraphRow.factor_bound {g : GraphRow} (hg : g.check = true)
    {j : Fin 1152} (hj : j.val + 1 ≤ g.hi) :
    (signFactor g.first * signFactor g.second) ^ 65536 ≤
      ((2 : ℝ) ^ (productPrice j + productSaving j))⁻¹ := by
  have hs := GraphRow.saving_ge hg hj
  rw [GraphRow.check, Bool.and_eq_true, decide_eq_true_eq] at hg
  rw [signFactor, signFactor, div_mul_div_comm, ← Nat.cast_mul, ← pow_add]
  exact (sign_power hg.1.2.2.1).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hs))

/-- Nonnegative factors whose arithmetic mean is bounded by a weight test. -/
def SignMean {n : ℕ} (f : Fin n → ℝ) (a : ℕ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ n * signFactor a

/-- Apply AM-GM over a positive number of positions. -/
theorem SignMean.prod_le {n a : ℕ} {f : Fin n → ℝ} (hf : SignMean f a) (hn : 0 < n) :
    ∏ i, f i ≤ signFactor a ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ _ : Fin n, (1 : ℝ) = n := by simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ 1) f
    (fun _ _ ↦ zero_le_one) (hsum.symm ▸ hn') (fun i _ ↦ hf.1 i)
  simp only [Real.rpow_one, one_mul, hsum] at h
  have h₁ := h.trans ((div_le_iff₀' hn').mpr hf.2)
  have hp := Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ hf.1 i
  have h₂ := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h₁ n
  rwa [Real.rpow_inv_natCast_pow hp hn.ne'] at h₂

/-- The two forms of the pack estimate. One may use the entire restriction
with a single mean bound, or two halves with a separate bound for each. -/
def GraphEstimate (x : ℝ) (g : GraphRow) : Prop :=
  (g.first = g.second ∧ ∃ f : Fin 131072 → ℝ, SignMean f g.first ∧ x ≤ ∏ i, f i) ∨
  (∃ f h : Fin 65536 → ℝ, SignMean f g.first ∧ SignMean h g.second ∧
    x ≤ (∏ i, f i) * ∏ i, h i)

/-- Both factorizations imply the same expression with two powers of 65536. -/
theorem GraphEstimate.bound {x : ℝ} {g : GraphRow} (h : GraphEstimate x g) :
    x ≤ (signFactor g.first * signFactor g.second) ^ 65536 := by
  rcases h with ⟨he, f, hf, hx⟩ | ⟨f, h, hf, hh, hx⟩
  · rw [← he, mul_pow, ← pow_add]
    exact hx.trans (hf.prod_le (by decide))
  rw [mul_pow]
  exact hx.trans (mul_le_mul (hf.prod_le (by decide)) (hh.prod_le (by decide))
    (Finset.prod_nonneg fun i _ ↦ hh.1 i) (pow_nonneg (by unfold signFactor; positivity) _))

/-- The sign estimates at the tabulated weights suffice for the moment in
`ProductClasses`, including all support and price bits. -/
theorem graph_moment {x : ℝ} (j : Fin 1152)
    (h : ∀ g ∈ graphRows, g.lo ≤ j.val + 1 → j.val + 1 ≤ g.hi → GraphEstimate x g) :
    x ≤ ((2 : ℝ) ^ (productPrice j + productSaving j))⁻¹ := by
  obtain ⟨g, hg, hlo, hhi, hc⟩ := graphRow_exists j
  exact (h g hg hlo hhi).bound.trans (GraphRow.factor_bound hc hhi)

/-- The inputs to the earlier count can be supplied as local label prices,
a raw rank for each code and bounds on the products of mean sign factors. -/
def graphClasses {Ω L : Type*} [Fintype Ω] [Fintype L] [DecidableEq L] (p : Law Ω)
    {D : L → Type*} [∀ l, Fintype (D l)] {c : (l : L) → D l → Fin 97}
    (hc : LabelPrices c) (hl : Fintype.card L = 12) (r : Ω → ((l : L) → D l) → ℕ)
    (hr : ∀ x, 0 < totalPrice c x → ∀ g ∈ graphRows,
      g.lo ≤ totalPrice c x → totalPrice c x ≤ g.hi →
      GraphEstimate (mean p (fun w ↦ ((2 : ℝ) ^ r w x)⁻¹)) g) :
    ProductClasses p ((l : L) → D l) :=
  hc.classes p hl r fun j x hx ↦ graph_moment j fun g hg hlo hhi ↦
    hr x (by rw [hx]; exact Nat.succ_pos _) g hg (by rwa [hx]) (by rwa [hx])

end

end LeanVM.Privacy
