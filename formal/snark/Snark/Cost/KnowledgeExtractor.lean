module

public import Snark.Cost.AgreementSet.End
public import Snark.EndToEnd.KnowledgeSoundness

/-!
# The extractor program

`compiledKnowledgeExtractor`, the cost-machine program `Snark.theorems_hold` (`snark/Snark.lean`) names as the end
statement's extractor (`LeanVM.extractorComputedBy`, `Snark/Statement/CostMachine.lean`): the compiled
agreement-set extractor behind its entry (`Cost/AgreementSet/Program.lean`).

* `extractorProgram_size_le`: its size is within `leanVmKnowledgeExtractorSizeBound`
  (`asProgram_size_le`, `Cost/AgreementSet/ProgramSize.lean`);
* the compiled extractor's price is proved within `asBudget` wherever it extracts (`asPrice_within`,
  `Cost/AgreementSet/End.lean`), within the statement's budget (`asBudget_le_statement`);
* **`extractorOf_extractorProgram`**: the extractor it computes is `transcriptExtractor`
  (`asExtractor_output`).
-/

namespace LeanVM.Cost

public section

/-- **The extractor's program**: the compiled agreement-set extractor behind its entry. -/
@[expose] def compiledKnowledgeExtractor : MachineProgram := AgreementSet.compiledASExtractor

/-- **The program's size is within `leanVmKnowledgeExtractorSizeBound`.** -/
theorem extractorProgram_size_le :
    compiledKnowledgeExtractor.size ≤ leanVmKnowledgeExtractorSizeBound :=
  AgreementSet.asProgram_size_le.trans (by decide)

/-- **The extractor `compiledKnowledgeExtractor` computes is `transcriptExtractor`**: its spec and
its price within `asBudget`, within the statement's budget (`asBudget_le_statement`). -/
theorem extractorOf_extractorProgram :
    LeanVM.extractorComputedBy compiledKnowledgeExtractor = transcriptExtractor := by
  funext prog input T proof
  exact AgreementSet.asExtractor_output leanVmKnowledgeExtractorSizeBound extractorProgram_size_le
    leanVmKnowledgeExtractorBudget Bounds.AgreementSet.asBudget_le_statement prog input T proof
end

end LeanVM.Cost
