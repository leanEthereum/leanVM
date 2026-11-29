module

public import LeanVM.Ram.Size
public import LeanVM.Cost.FlatExtractorProgram

/-!
# The flat extractor's RAM program, evaluated

A firewall (`AGENTS.md`): one kernel evaluation over the flat extractor's bodies
(`flatExtractorBodies`, `Cost/FlatExtractorProgram.lean`), in a module of its own that imports only
the program's definition. Its indices increase from `0`, so its bodies in order are
`densify 0 flatExtractorBodies` (`ofList_toList`); the evaluation gives the size of its
compilation (`ramSizeOf`, `compile_size`), its length, the support of its literals (it holds none)
and its heap's base and largest frame (`extractorRam_supported`, `extractorRam_size`,
`extractorRam_layout`, which `Cost/KnowledgeExtractor.lean` cites).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineProgram Term flatExtractorBodies compiledFlatExtractor)

@[expose] public section

/-- **The evaluation.** -/
theorem extractorRam_eval :
    incrFromB 0 flatExtractorBodies = true ∧
      ramSizeOf (densify 0 flatExtractorBodies) = 299157 ∧
      ramLengthOf (densify 0 flatExtractorBodies) = 124601 ∧
      termsMax badLiteral (densify 0 flatExtractorBodies) = 0 ∧
      (layoutOf ⟨densify 0 flatExtractorBodies⟩).heapBase +
        (layoutOf ⟨densify 0 flatExtractorBodies⟩).maxFrame = 712 := by
  decide +kernel

theorem extractorRam_ne : flatExtractorBodies ≠ [] := List.cons_ne_nil _ _

theorem extractorRam_supported_size :
    RamSupported compiledFlatExtractor = true ∧ (compile compiledFlatExtractor).size = 299157 :=
  eval_ofList extractorRam_eval.1 extractorRam_ne extractorRam_eval.2.1 extractorRam_eval.2.2.1
    (by decide) extractorRam_eval.2.2.2.1

/-- The compilation covers the flat extractor. -/
theorem extractorRam_supported : RamSupported compiledFlatExtractor = true :=
  extractorRam_supported_size.1

/-- **The size of the flat extractor's compilation.** -/
theorem extractorRam_size : (compile compiledFlatExtractor).size = 299157 :=
  extractorRam_supported_size.2

/-- The heap's base and the largest frame. -/
theorem extractorRam_layout :
    (layoutOf compiledFlatExtractor).heapBase + (layoutOf compiledFlatExtractor).maxFrame =
      712 := by
  rw [show compiledFlatExtractor = MachineProgram.ofList flatExtractorBodies from rfl,
    layoutOf_ofList (IncrFrom.of_incrFromB extractorRam_eval.1) extractorRam_ne]
  exact extractorRam_eval.2.2.2.2

end

end LeanVM.Ram
