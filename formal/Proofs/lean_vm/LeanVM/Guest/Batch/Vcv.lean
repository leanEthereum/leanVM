module

public import Security.LeanVmGuestSoundness
public import Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The batching game in VCVio

The batching game of `Security/LeanVmGuestSoundness.lean` (`batchingGame`, `BatchingSound`) in VCVio, its
bound in `ℝ≥0∞`. `Guest/Batch/End.lean` proves the statement's form from it.
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-- A batching adversary, in VCVio. -/
abbrev BatchingAdversaryVcv : Type :=
  OracleComp Common.RandomPermutationOracles (List ChildClaims × BatchingHints)

/-- The batching game, in VCVio (`batchingGame`'s). -/
def batchingGameVcv (adversary : BatchingAdversaryVcv) :
    OracleComp Common.RandomPermutationOracles (List ChildClaims × Option BytecodeClaim) := do
  let (children, hints) ← adversary
  let deferred ← batchWith Common.queryPermutation (Nat.log2 (bytecodeWords guestProgram).length)
    children hints
  pure (children, deferred)

/-- **The batching in the random-permutation model**, in VCVio (`BatchingSound`'s). -/
def BatchingSoundVcv : Prop :=
  let bytecode := bytecodeWords guestProgram
  ∀ (adversary : BatchingAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let (children, deferred) ← Common.runWithRandomPermutation (batchingGameVcv adversary)}[
      (∃ claim ∈ deferred, claim.Holds bytecode) ∧
        ¬ ChildBytecodeClaimsHold bytecode children] ≤
      (Q + 2 ^ 9 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 187 +
        (Q + 2 ^ 9 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255

end

end LeanVM.Guest.Batch
