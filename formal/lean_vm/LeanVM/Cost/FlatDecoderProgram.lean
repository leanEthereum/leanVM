module

public import LeanVM.Cost.Decoder.Top
public import LeanVM.Cost.Flat.Compiled
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Cost.ExtractorProgram

/-!
# The flat decoder's program

The flat decoder (`decoderFlat`: the flat input parsed, the top on the program, `κ` and the
memory vector, its decoding flattened), compiled (`decoderFlatC`, the memory vector passed as the
memory's array, `cost_memory_vector`), and its program (`compiledFlatDecoder`: the entry at `0`,
then the compiled bodies), in a module of their own so that the evaluations over the program
(`Ram/DecoderSize.lean`) import its definition and not the proofs about it
(`Cost/DecoderSpec.lean`).
-/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics LeanVM.Cost.Decoder LeanVM.Node

public section

cost_memory_vector memoryVectorC

/-- **The flat decoder**: the flat input parsed, the top on the program, `κ` and the memory vector,
its decoding's encoding, or nothing. -/
@[expose] noncomputable def decoderFlat (a : Array ℕ) : List ℕ :=
  match parseDecoderInput a with
  | some ⟨prog, t⟩ => Flat.flatDecoding (decTop prog t.logMemorySize (memoryVector t.memory))
  | none => []

cost_compile decoderFlatC := decoderFlat

/-- The program's bodies: the entry at `0`, then the compiled flat decoder's. -/
@[expose] def flatDecoderBodies : List (ℕ × Term) :=
  (0, Flat.flatEntryBody decoderFlatC.costIdx) :: decoderFlatC.costDeps

/-- **The compiler's decoder program**: `decoderFlat` compiled, its entry `0`. -/
@[expose] def compiledFlatDecoder : MachineProgram := MachineProgram.ofList flatDecoderBodies

theorem flatDecoder_indices_increasing :
    increasingFrom 0 (decoderFlatC.costDeps.map (·.1)) = true := by
  decide +kernel

theorem flatDecoder_includes_all : Includes compiledFlatDecoder flatDecoderBodies :=
  includes_ofList _ (by
    rw [flatDecoderBodies, List.map_cons]
    exact nodup_of_increasing flatDecoder_indices_increasing)

theorem flatDecoder_includes : Includes compiledFlatDecoder decoderFlatC.costDeps :=
  flatDecoder_includes_all.mono fun _ hp ↦ List.mem_cons_of_mem _ hp

theorem flatDecoder_entry :
    compiledFlatDecoder[0]? = some (Flat.flatEntryBody decoderFlatC.costIdx) :=
  flatDecoder_includes_all.get List.mem_cons_self

/-- **The compiled flat decoder's run**: the entry calls `decoderFlat`'s body. -/
theorem compiledFlatDecoder_costSpec (a : Array ℕ) :
    RunsBody compiledFlatDecoder 0 [encodeValue a] (encodeValue (decoderFlat a))
      (machineCost compiledFlatDecoder decoderFlatC.costIdx [encodeValue a] + 2) :=
  Flat.runsBody_flatEntry flatDecoder_entry (decoderFlatC.costSpec _ flatDecoder_includes a)

end

end LeanVM.Cost
