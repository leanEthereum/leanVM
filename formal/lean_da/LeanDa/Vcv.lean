module

public import Statement.LeanDa
public import Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# LeanDA's binding statements in VCVio

The end statements' games and binding statements with VCVio's adversaries, permutation
(`runWithRandomPermutation`) and `ℝ≥0∞` bounds. `LeanDa/EndRpm.lean` proves the statement's forms
from them.
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace LeanDa

abbrev PositionBindingAdversaryVcv (r : ℕ) :=
  OracleComp RandomPermutationOracles
    (LeanVM.Protocol.Digest256 × Fin (r * cellsPerRow) × Cell × CellOpening × Cell × CellOpening)

def positionBindingGameVcv (r : ℕ) (adversary : PositionBindingAdversaryVcv r) :
    OracleComp RandomPermutationOracles Bool := do
  let (commitment, position, cell, opening, cell', opening') ← adversary
  let b ← verifyCellWith queryPermutation r commitment position cell opening
  let b' ← verifyCellWith queryPermutation r commitment position cell' opening'
  pure (decide (cell ≠ cell') && b && b')

abbrev MembershipAdversaryVcv (r : ℕ) :=
  OracleComp RandomPermutationOracles (LeanVM.Protocol.Digest256 × (Fin (r * cellsPerRow) → Cell))

noncomputable def membershipGameVcv (r : ℕ) (adversary : MembershipAdversaryVcv r) :
    OracleComp RandomPermutationOracles (Bool × (Fin (r * cellsPerRow) → Cell)) := do
  let (root, cells) ← adversary
  let accepted ← relationWith queryPermutation root cells
  pure (accepted, cells)

/-- `LeanDaPositionBinding` in VCVio. -/
abbrev LeanDaPositionBindingVcv : Prop :=
  ∀ (r : ℕ) (adversary : PositionBindingAdversaryVcv r) (Q : ℕ),
    QueryCostAtMost (positionBindingGameVcv r adversary) permutationCallCost Q →
      Pr{let b ← runWithRandomPermutation (positionBindingGameVcv r adversary)}[b = true] ≤
        ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- `LeanDaMembershipSound` in VCVio. -/
abbrev LeanDaMembershipSoundVcv : Prop :=
  ∀ (r : ℕ), r ≤ maxRows → ∀ (adversary : MembershipAdversaryVcv r) (Q : ℕ),
    QueryCostAtMost adversary permutationCallCost Q →
      Pr{let out ← runWithRandomPermutation (membershipGameVcv r adversary)}[
          out.1 = true ∧ ¬ IsCodewordMatrix out.2] ≤
        ((Q : ℝ≥0∞) + 2 ^ 10) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          ((Q : ℝ≥0∞) + 2 ^ 19) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 247

end LeanDa

end
