/-
  LeanVM.Protocol.Whir.Params.Slack

  Per-shape near-tuple counts of the fold rounds, and the lift's error they give.
-/

module

public import LeanVM.Protocol.Whir.Params.Deployed
public import LeanVM.Protocol.Whir.Sound.Tuple
import Common.Linear

/-!
# The fold rounds' near tuples and the lift's error

When the extractor's replay stops at a permutation answer missing from the adversary's log, an
extraction can still fail at a fold round whose challenge is fresh, through a bad `α`: one per
near tuple of the round, at its threshold (`card_tlist_round_le`). For every admissible shape, by
kernel evaluation (`shape_counts`):

* `roundListSum`: the near-tuple bounds `jl n_i (thr_i j) deg_i` of every fold round `j` of every
  level `i`, at most `4938`: wholly fresh rounds, each passing the `7`-bit fold grind, `2^-135`
  per tuple;
* `roundListsLe μ R 296`: every round's bound is at most `296`: the round whose `β` is fresh,
  `2^-128` per tuple.

`Sound.liftError` sums them at the caps, at most `80 · 2^-125` (`Sound.liftError_le`).
-/

namespace LeanVM.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-! ## The counts of a shape -/

/-- Round `j`'s near-tuple bound of a level, `jl n (thr j) deg`. -/
abbrev roundList (P : LevelCode) (j : ℕ) : ℕ := jl P.n (P.thr j) P.deg

/-- The near-tuple bounds of every fold round. -/
def roundListSum (μ R : ℕ) : ℕ :=
  ((List.range (levelsOf μ R).length).map fun i ↦
    ((List.range (codesOf μ R i).ℓ).map fun j ↦ roundList (codesOf μ R i) j).sum).sum

/-- Every fold round's near-tuple bound is at most `c`. -/
def roundListsLe (μ R c : ℕ) : Bool :=
  (List.range (levelsOf μ R).length).all fun i ↦
    (List.range (codesOf μ R i).ℓ).all fun j ↦ decide (roundList (codesOf μ R i) j ≤ c)

/-- Every level's first threshold has the Johnson gap. -/
def levelGaps (μ R : ℕ) : Bool :=
  (List.range (levelsOf μ R).length).all fun i ↦
    decide ((codesOf μ R i).n * (codesOf μ R i).deg < (codesOf μ R i).thr 0 * (codesOf μ R i).thr 0)

/-- **The counts of every admissible shape.** -/
theorem shape_counts : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    levelGaps μ R = true ∧ roundListSum μ R ≤ 4938 ∧ roundListsLe μ R 296 = true := by
  decide +kernel

theorem shape_counts_of {μ R : ℕ} (h : Whir.Admissible μ R) :
    levelGaps μ R = true ∧ roundListSum μ R ≤ 4938 ∧ roundListsLe μ R 296 = true :=
  shape_counts μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h

theorem roundListSum_le {μ R : ℕ} (h : Whir.Admissible μ R) : roundListSum μ R ≤ 4938 :=
  (shape_counts_of h).2.1

/-- **One round's near-tuple bound** is at most `296`. -/
theorem roundList_le {μ R : ℕ} (h : Whir.Admissible μ R) {i : ℕ} (hi : i < (levelsOf μ R).length)
    {j : ℕ} (hj : j < (codesOf μ R i).ℓ) : roundList (codesOf μ R i) j ≤ 296 := by
  have h1 := (shape_counts_of h).2.2
  simp only [roundListsLe, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  exact h1 i hi j hj

/-- A list sum over `range` is the `Finset` sum. -/
theorem list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem roundListSum_eq (μ R : ℕ) :
    roundListSum μ R = ∑ i ∈ Finset.range (levelsOf μ R).length,
      ∑ j ∈ Finset.range (codesOf μ R i).ℓ, roundList (codesOf μ R i) j := by
  simp only [roundListSum, list_sum_range]

/-! ## A round's near tuples -/

/-- A round's threshold is at least its level's first. -/
theorem thr_zero_le (P : LevelCode) (j : ℕ) : P.thr 0 ≤ P.thr j := by
  simp only [LevelCode.thr]
  omega

/-- **A fold round's near tuples**: at round `j` of level `i`, at most `jl n (thr j) deg`. -/
theorem card_tlist_round_le {μ R : ℕ} (h : Whir.Admissible μ R) {i : ℕ}
    (hi : i < (levelsOf μ R).length) (j : ℕ) {ρ : Type} [Fintype ρ]
    (Q : ρ → Fin (codesOf μ R i).n → E) :
    (tlist (codesOf μ R i).dom Q ((codesOf μ R i).thr j) (codesOf μ R i).deg).card ≤
      roundList (codesOf μ R i) j := by
  have h1 := (shape_counts_of h).1
  simp only [levelGaps, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  have := thr_zero_le (codesOf μ R i) j
  exact card_tlist_le_jl _ _ _ _ ((h1 i hi).trans_le (Nat.mul_le_mul this this))

end
end LeanVM.Protocol.Whir.Params

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Protocol.Whir.Params
open scoped ENNReal

@[expose] public section

/-! ## The error -/

/-- **The lift's error**, at the caps over every admissible shape: a bad `α` at the wholly fresh
rounds (`roundListSum · 2^-135`), and at the round whose `β` is fresh (`296 · 2^-128`). -/
noncomputable def liftError : ℝ≥0∞ :=
  ((4938 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 135 + ((296 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

theorem liftError_le : liftError ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
  have h1 : ((4938 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 135 ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 :=
    natMul_inv_pow_le (by norm_num)
  have h2 : ((296 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 ≤ (2 : ℝ≥0∞)⁻¹ ^ 119 :=
    natMul_inv_pow_le (by norm_num)
  have e119 : (2 : ℝ≥0∞)⁻¹ ^ 119 = 2 ^ 6 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
    (Common.two_pow_mul_inv_pow 6 119).symm
  have e122 : (2 : ℝ≥0∞)⁻¹ ^ 122 = 2 ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
    (Common.two_pow_mul_inv_pow 3 122).symm
  unfold liftError
  calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 + (2 : ℝ≥0∞)⁻¹ ^ 119 := add_le_add h1 h2
    _ = 72 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
        rw [e119, e122]
        ring
    _ ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by gcongr; norm_num

end
end LeanVM.Protocol.EndToEnd.Sound
