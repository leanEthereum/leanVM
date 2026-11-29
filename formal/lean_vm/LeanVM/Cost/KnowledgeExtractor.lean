module

public import LeanVM.Cost.AS.End
public import LeanVM.Protocol.KnowledgeSoundness
public import LeanVM.Machine.Translate
import LeanVM.Machine.Bridge
import LeanVM.Machine.ExtractorSize

/-!
# The extractor program

`Machine.knowledgeExtractorProgram`, the program of the statement's machine `LeanVM.theorems_hold`
names as the end statement's extractor (`LeanVM.extractorComputedBy`,
`Statement/CostMachine.lean`): the compiled agreement-set extractor behind its entry
(`Cost/AS/Program.lean`), translated (`Machine.translate`).

* its size is within `leanVmKnowledgeExtractorSizeBound` (`translate_asProgram_size_le`,
  `Machine/ExtractorSize.lean`);
* the compiled extractor's price is proved within `asBudget` wherever it extracts
  (`asPrice_within`, `Cost/AS/End.lean`), the translation's at most eight times it
  (`Machine.simulate`), within the statement's budget (`asBudget_le_statement`);
* **`extractorOf_knowledgeExtractorProgram`**: the extractor it computes is `transcriptExtractor`.
-/

namespace LeanVM.Cost

public section

/-- **The compiler's extractor program**: the compiled agreement-set extractor behind its entry. -/
@[expose] def compiledKnowledgeExtractor : MachineProgram := AS.compiledASExtractor

end

end LeanVM.Cost

namespace LeanVM.Machine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Cost LeanVM.Cost.AS LeanVM.Extraction.AS Common

public section

/-- **The extractor's program**: the compiled agreement-set extractor, translated. -/
@[expose] def knowledgeExtractorProgram : Program := translate compiledKnowledgeExtractor

/-- **The program's size is within `leanVmKnowledgeExtractorSizeBound`.** -/
theorem knowledgeExtractorProgram_size_le :
    knowledgeExtractorProgram.size ≤ leanVmKnowledgeExtractorSizeBound :=
  translate_asProgram_size_le.trans (by decide)

/-- **The extractor `knowledgeExtractorProgram` computes is `transcriptExtractor`**: the compiled
extractor's entry runs on every input (`runsBody_entry`), so the translation's does at most eight
times the price (`outputWithin_translate`), within the statement's budget where the extraction
succeeds (`asPrice_within`, `asBudget_le_statement`); where it fails, any output decodes to no
execution (`outputWithin_translate_eq`). -/
theorem extractorOf_knowledgeExtractorProgram :
    LeanVM.extractorComputedBy knowledgeExtractorProgram = transcriptExtractor := by
  funext prog input T proof
  have hP : Supported compiledASExtractor := asProgram_supported
  have hrun := extractLC.costSpec compiledASExtractor asProgram_includes prog input
    (permutationQueries T) proof
  obtain ⟨c, hc, hentry⟩ := runsBody_entry asProgram_entry hrun
  change c ≤ machineCost compiledASExtractor extractLC.costIdx [encodeValue prog, encodeValue input,
    encodeValue (permutationQueries T), encodeValue proof] + 14 at hc
  change Cost.RunsBody compiledASExtractor 0
    [Cost.encodeLeanVmKnowledgeExtractorInput prog input T proof] _ c at hentry
  have hx : Machine.encodeLeanVmKnowledgeExtractorInput prog input T proof =
      trValue (Layout.ofProgram compiledASExtractor).keys
        (Cost.encodeLeanVmKnowledgeExtractorInput prog input T proof) := by
    simp [Machine.encodeLeanVmKnowledgeExtractorInput, Cost.encodeLeanVmKnowledgeExtractorInput]
  have hfree :
      closureFree (Cost.encodeLeanVmKnowledgeExtractorInput prog input T proof) = true := by
    simp [Cost.encodeLeanVmKnowledgeExtractorInput]
  show (Machine.outputWithin (translate compiledASExtractor) leanVmKnowledgeExtractorSizeBound
      (Machine.leanVmKnowledgeExtractorBudget (Machine.announcedStackLog prog proof)
        (permutationQueries T).length)
      (Machine.encodeLeanVmKnowledgeExtractorInput prog input T proof)).bind
      (Machine.decodeExecution prog) = extractL prog input (permutationQueries T) proof
  rw [hx]
  cases ho : extractL prog input (permutationQueries T) proof with
  | none =>
    rw [ho] at hentry
    cases hout : Machine.outputWithin (translate compiledASExtractor)
        leanVmKnowledgeExtractorSizeBound
        (Machine.leanVmKnowledgeExtractorBudget (Machine.announcedStackLog prog proof)
          (permutationQueries T).length)
        (trValue (Layout.ofProgram compiledASExtractor).keys
          (Cost.encodeLeanVmKnowledgeExtractorInput prog input T proof)) with
    | none => rfl
    | some w =>
      rw [outputWithin_translate_eq hP hentry hfree hout]
      simp [unwrapOption, decodeExecution_empty]
  | some t =>
    rw [ho] at hentry
    have hb := asPrice_within prog input T proof t ho
    have hB := Bounds.AS.asBudget_le_statement (Machine.announcedStackLog prog proof)
      (permutationQueries T).length
    rw [outputWithin_translate hP hentry hfree knowledgeExtractorProgram_size_le (by omega)]
    simp [unwrapOption, decodeExecution_encode]

end

end LeanVM.Machine
