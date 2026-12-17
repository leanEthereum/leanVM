/-
  LeanVM.Protocol.Whir.Params.Slack

  Per-shape list counts of the fold rounds, and the lift's error they give.
-/

module

public import LeanVM.Protocol.Whir.Params.Deployed
public import LeanVM.Protocol.Whir.Sound.Tuple
import Common.Linear

/-!
# The fold rounds' lists and the lift's error

When the extractor's replay stops at a permutation answer missing from the adversary's log, an
extraction can still fail at a fold round whose challenge is fresh, through a bad `α`: one per
tuple of the round's list (`Sound.card_badAlpha_le`), at most the level's list bound
`jl n A d` (`card_tlist_round_le`). For every admissible shape, by kernel evaluation
(`shape_counts`), `roundListSum`, the list bounds of every fold round of every level, is at most
`2^19`. No fold round grinds, so a fresh round's error is its list over `|E| = 2^192`, and
`Sound.liftError`, their sum at the cap, is at most `2^-173` (`Sound.liftError_le`).
-/

namespace LeanVM.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-! ## The counts of a shape -/

/-- The list bounds of every fold round: level `i`'s `ℓ_i` rounds, `jl n_i A_i d_i` each. -/
def roundListSum (μ R : ℕ) : ℕ :=
  ((List.range (certsOf μ R).length).map fun i ↦
    (codesOf μ R i).ℓ * (codesOf μ R i).listMax).sum

/-- **The counts of every admissible shape.** -/
theorem shape_counts : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    roundListSum μ R ≤ 2 ^ 19 := by
  decide +kernel

theorem roundListSum_le {μ R : ℕ} (h : Whir.Admissible μ R) : roundListSum μ R ≤ 2 ^ 19 :=
  shape_counts μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h

/-- A list sum over `range` is the `Finset` sum. -/
theorem list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem roundListSum_eq (μ R : ℕ) :
    roundListSum μ R = ∑ i ∈ Finset.range (certsOf μ R).length,
      ∑ _j ∈ Finset.range (codesOf μ R i).ℓ, (codesOf μ R i).listMax := by
  simp only [roundListSum, list_sum_range, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## A round's list -/

/-- **A fold round's list**: at every round of level `i`, at most the level's list bound. -/
theorem card_tlist_round_le {μ R : ℕ} (h : Whir.Admissible μ R) {i : ℕ}
    (h1 : 1 ≤ (codesOf μ R i).ℓ) {ρ : Type} [Fintype ρ] (Q : ρ → Fin (codesOf μ R i).n → E) :
    (tlist (codesOf μ R i).dom Q (codesOf μ R i).A (codesOf μ R i).deg).card ≤
      (codesOf μ R i).listMax :=
  card_tlist_le_jl _ _ _ _ ((deployedBounds (shapeOK_of_admissible h) i).gap h1)

end
end LeanVM.Protocol.Whir.Params

namespace LeanVM.Protocol.EndToEnd.Sound

open scoped ENNReal

@[expose] public section

/-! ## The error -/

/-- **The lift's error**, at the cap over every admissible shape: a bad `α` at a fresh fold round,
`roundListSum ≤ 2^19` tuples over `|E| = 2^192`. -/
noncomputable def liftError : ℝ≥0∞ := ((2 ^ 19 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 192

theorem liftError_le : liftError ≤ (2 : ℝ≥0∞)⁻¹ ^ 173 :=
  Whir.Params.natMul_inv_pow_le (by norm_num)

end
end LeanVM.Protocol.EndToEnd.Sound
