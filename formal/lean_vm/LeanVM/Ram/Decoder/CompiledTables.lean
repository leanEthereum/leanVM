module

public import LeanVM.Ram.Decoder.Lib
public import LeanVM.Ram.Extractor.CompiledRunner
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: the tables

The lane table's reads (`indexR`, `wordR`, `fetchR`), the logarithm off it (`dlR`), the tables'
fill (`tablesR`) and the unchecked step (`stepR`): `Guest/DecodeR/Tables.lean`, `Decode.lean`.
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.fillPcs := fun _ _ n ↦ n

ram_compile indexRC := indexR

ram_compile wordRC := @wordR

ram_compile fetchRC := fetchR

ram_compile dlRC := dlR

ram_compile tablesRC := tablesR

ram_compile stepRC := @stepR

end

end LeanVM.Ram.Decoder
