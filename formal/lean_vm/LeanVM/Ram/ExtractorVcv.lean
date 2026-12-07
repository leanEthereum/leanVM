module

public import LeanVM.Protocol.ExperimentVcv
public import Statement.CostMachine

/-!
# The extractor a program computes, on VCVio's log

The statement's extractor of a program on its own log (`Statement/CostMachine.lean`) on VCVio's: its
input encoding and `extractorComputedByVcv`.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open Common (OracleQueryLog PermutationQuery)

namespace CostMachine

instance {S : Type} [Encode S] : Encode (PermutationQuery S) :=
  .via fun | .forward x => (0, x) | .inverse y => (1, y)

/-- The extractor's input from VCVio's log (`encodeLeanVmKnowledgeExtractorInput`'s). -/
def encodeLeanVmKnowledgeExtractorInputVcv (program : Semantics.LeanIsaProgram)
    (input : PublicInput) (transcript : OracleQueryLog) (proof : Proof) : List ℕ :=
  encode program ++ encode input ++ encode (permutationQueriesVcv transcript) ++ encode proof

end CostMachine

/-- The extractor a program computes, on VCVio's log (`extractorComputedBy`'s). -/
def extractorComputedByVcv (knowledgeExtractorProgram : CostMachine.Program) :
    StraightLineExtractorVcv :=
  fun program input transcript proof ↦
    (CostMachine.output knowledgeExtractorProgram
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog program proof)
          (permutationQueriesVcv transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv program input transcript proof)).bind
          (CostMachine.decodeExecution program)

end LeanVM

end
