module

public import LeanVM.Cost.AS.Top
public import LeanVM.Cost.Flat.Compiled
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Cost.ExtractorProgram
import all LeanVM.Protocol.Extraction.AS.Lite

/-!
# The flat extractor's program

The flat extractor (`extractorFlat`: the input parsed, the agreement-set extractor, its execution
flattened), compiled (`extractorFlatC`), and its program (`compiledFlatExtractor`: the entry at
`0`, then the compiled bodies), in a module of their own so that the evaluations over the program
(`Ram/ExtractorSize.lean`) import its definition and not the proofs about it
(`Cost/KnowledgeExtractor.lean`).
-/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Extraction.AS Common
open LeanVM.Extraction.Fast

public section

/-- **The flat extractor**: the input parsed, the agreement-set extractor, its execution's
encoding, or nothing. -/
@[expose] def extractorFlat (a : Array ℕ) : List ℕ :=
  match parseExtractorInput a with
  | some (prog, input, qs, π) =>
    match extractL prog input qs π with
    | some t => Flat.flatExecution t
    | none => []
  | none => []

cost_compile extractorFlatC := extractorFlat

/-- The program's bodies: the entry at `0`, then the compiled flat extractor's. -/
@[expose] def flatExtractorBodies : List (ℕ × Term) :=
  (0, Flat.flatEntryBody extractorFlatC.costIdx) :: extractorFlatC.costDeps

/-- **The compiler's extractor program**: `extractorFlat` compiled, its entry `0`. -/
@[expose] def compiledFlatExtractor : MachineProgram := MachineProgram.ofList flatExtractorBodies

theorem flatExtractor_indices_increasing :
    increasingFrom 0 (extractorFlatC.costDeps.map (·.1)) = true := by
  decide +kernel

theorem flatExtractor_includes_all : Includes compiledFlatExtractor flatExtractorBodies :=
  includes_ofList _ (by
    rw [flatExtractorBodies, List.map_cons]
    exact nodup_of_increasing flatExtractor_indices_increasing)

theorem flatExtractor_includes : Includes compiledFlatExtractor extractorFlatC.costDeps :=
  flatExtractor_includes_all.mono fun _ hp ↦ List.mem_cons_of_mem _ hp

theorem flatExtractor_entry :
    compiledFlatExtractor[0]? = some (Flat.flatEntryBody extractorFlatC.costIdx) :=
  flatExtractor_includes_all.get List.mem_cons_self

/-- **The compiled flat extractor's run**: the entry calls `extractorFlat`'s body. -/
theorem compiledFlatExtractor_costSpec (a : Array ℕ) :
    RunsBody compiledFlatExtractor 0 [encodeValue a] (encodeValue (extractorFlat a))
      (machineCost compiledFlatExtractor extractorFlatC.costIdx [encodeValue a] + 2) :=
  Flat.runsBody_flatEntry flatExtractor_entry
    (extractorFlatC.costSpec _ flatExtractor_includes a)

end

end LeanVM.Cost
