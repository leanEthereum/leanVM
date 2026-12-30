module

public import Security.AggregateSoundness
public import LeanVM.Protocol.ExperimentVcv

/-!
# `AggregateKnowledgeSoundness` in VCVio

`AggregateKnowledgeSoundness` of `Security/AggregateSoundness.lean` over VCVio's oracle
computations, its bound in `ℝ≥0∞`. `LeanVM/Aggregate/Soundness.lean` proves the two forms
equivalent.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open Common (RandomPermutationOracles queryPermutation runWithRandomPermutation OracleQueryLog)

/-- `aggregateKnowledgeSoundnessExperiment` in VCVio, run against VCVio's lazily sampled
permutation. -/
noncomputable def aggregateKnowledgeSoundnessExperimentVcv
    (adversary : OracleComp RandomPermutationOracles (AggregateClaims × AggregateProof)) :
    ProbComp (AggregateClaims × AggregateProof × OracleQueryLog × Bool) :=
  runWithRandomPermutation do
    let ((claims, proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← proof.verifyWith queryPermutation claims
    return (claims, proof, transcript, accepted)

/-- `AggregateKnowledgeSoundness` in VCVio. -/
def AggregateKnowledgeSoundnessVcv (guestWitnessDecoder : CostMachine.Program)
    (extractor : StraightLineExtractorVcv) : Prop :=
  ∀ (adversary : OracleComp RandomPermutationOracles (AggregateClaims × AggregateProof)) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let (claims, proof, transcript, accepted) ←
        aggregateKnowledgeSoundnessExperimentVcv adversary}[
      accepted = true ∧
        ¬ ∃ (execution : Execution Guest.guestProgram) (decoding : Decoding),
          extractor Guest.guestProgram
              (.ofDigest (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)))
              transcript proof.proof = some execution ∧
            CostMachine.output guestWitnessDecoder (guestWitnessDecoderBudget execution)
                (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
              some (CostMachine.encode decoding) ∧
            ExplainsStatement (statement claims proof) decoding] ≤
      knowledgeSoundnessBoundVcv Q

end LeanVM.Aggregate

end
