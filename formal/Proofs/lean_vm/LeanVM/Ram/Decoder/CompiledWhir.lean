module

public import LeanVM.Ram.Decoder.CompiledRead
public import LeanVM.Guest.DecodeR.Whir
public import LeanVM.Ram.Extractor.CompiledUpTo
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: a child's proof

`Guest/DecodeR/Whir.lean`: the queries' openings (`openingsR`), a loop's iterations (`oqItersR`),
a level's openings (`levelR`, `levelsR`), the proof `verify_sub` checks, off its frame (`vsPiR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.levelsR := fun _ _ _ _ _ _ _ cs ↦ cs.length

ram_compile openingsRC := @openingsR

ram_compile oqItersRC := @oqItersR

ram_compile levelRC := @levelR

ram_compile levelsRC := @levelsR

ram_compile vsPiRC := @vsPiR

end

end LeanVM.Ram.Decoder
