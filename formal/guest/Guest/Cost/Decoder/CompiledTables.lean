module

public import LeanVM.Ram.LangGuest
public import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: the tables

The lane table's reads (`indexR`, `wordR`, `fetchR`), the logarithm off it (`dlR`), the tables'
fill (`tablesR`) and the unchecked step (`stepR`): `Guest/DecodeR/Tables.lean`, `Decode.lean`.
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

ram_compile indexRC := indexR

ram_compile wordRC := @wordR

ram_compile fetchRC := fetchR

ram_compile dlRC := dlR

ram_compile tablesRC := tablesR

ram_compile stepRC := @stepR

end

end LeanVM.Ram.Decoder
