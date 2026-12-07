module

public import Statement.Corollaries
public import LeanVM.Protocol.ExperimentVcv

/-!
# The corollaries in VCVio

`GuestProverComplete` and `AggregateSound` of `Statement/Corollaries.lean` over VCVio's oracle
computations, their bounds in `ℝ≥0∞`. `LeanVM/Corollaries.lean` proves the statement's forms from
them.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- `guestCompletenessExperiment` in VCVio, run against VCVio's lazily sampled permutation. -/
noncomputable def guestCompletenessExperimentVcv
    (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) :
    ProbComp (GuestChoice × Bool) :=
  Common.runWithRandomPermutation do
    let c ← adversary
    let accepted ← proveAndVerify Common.queryPermutation guestProgram
      (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
      (guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
    return (c, accepted)

/-- `GuestProverComplete` in VCVio. -/
def GuestProverCompleteVcv : Prop :=
  ∀ (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← guestCompletenessExperimentVcv adversary}[
        outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

end LeanVM.Guest.Completeness

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- `AggregateSound` in VCVio. -/
def AggregateSoundVcv (guestWitnessDecoder : LeanVM.CostMachine.Program)
    (extractor : StraightLineExtractorVcv) : Prop :=
  ∀ (adversary : RandomPermutationAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentVcv adversary}[∃ statement : NodeStatement,
      outcome.accepted ∧ outcome.program = Guest.guestProgram ∧
      publicInputDigest outcome.input =
        statementDigest (deployedIv Guest.guestProgram) statement ∧
      statement.deferredClaim.Holds (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ execution : Execution outcome.program, ∃ decoding : Decoding,
        extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
        CostMachine.output guestWitnessDecoder (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput outcome.program execution) =
            some (CostMachine.encode decoding) ∧
        ExplainsStatement statement decoding] ≤
      knowledgeSoundnessBoundVcv Q

end LeanVM.Node
