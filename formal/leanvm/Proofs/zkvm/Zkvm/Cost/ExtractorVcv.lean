module

public import Zkvm.ExperimentVcv
public import Security.Snark

/-!
# The extractor a program computes, on VCVio's log

The statement's extractor of a program on its own log (`extractorComputedBy`, `Security/Snark.lean`)
on VCVio's: its input encoding and `extractorComputedByVcv`.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics Iop Snark
open Common (OracleQueryLog PermutationQuery)
open Cost.Machine

namespace CostMachine

instance {S : Type} [Encode S] : Encode (PermutationQuery S) :=
  .via fun | .forward x => (0, x) | .inverse y => (1, y)

/-- The extractor's input from VCVio's log (`encodeLeanVmKnowledgeExtractorInput`'s). -/
def encodeLeanVmKnowledgeExtractorInputVcv (program : Semantics.LeanIsaProgram)
    (input : PublicInput) (transcript : OracleQueryLog) (proof : Proof) : List ℕ :=
  encode program ++ encode input ++ encode (permutationQueriesVcv transcript) ++ encode proof

end CostMachine

/-- The extractor a program computes, on VCVio's log (`extractorComputedBy`'s). -/
def extractorComputedByVcv (knowledgeExtractorProgram : Cost.Machine.Program) :
    StraightLineExtractorVcv :=
  fun x transcript proof ↦
    (Cost.Machine.output knowledgeExtractorProgram
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog x.1 proof)
          (permutationQueriesVcv transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv x.1 x.2 transcript proof)).bind
          (CostMachine.decodeExecution x.1)

end LeanVM

end
