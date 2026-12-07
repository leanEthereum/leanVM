module

public import LeanVM.Ram.Decoder.CompiledTables
import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: the replay

The replay filing the entries (`Guest/DecodeR/Decode.lean`): a call's key (`entryAddrR`), the
precondition off its table (`preR`), a state filed (`fileR`), the replay (`replayR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.packWordsR := fun _ _ _ _ n _ ↦ n

ram_compile entryAddrRC := @entryAddrR

ram_compile preRC := @preR

ram_compile fileRC := @fileR

ram_compile replayRC := @replayR

end

end LeanVM.Ram.Decoder
