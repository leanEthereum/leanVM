module

public import LeanVM.Ram.Decoder.Lib

/-!
# The fast decoder compiled: the discrete logarithm

The readers' fallback logarithm: `Extraction.Fast.discreteLogWith` in tables given, and the
tables (`discreteLogTables`), built once by the entry.
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

open LeanVM.Extraction.Fast in
ram_compile discreteLogWithC := discreteLogWith

open LeanVM.Extraction.Fast in
ram_compile discreteLogTablesC := discreteLogTables

end

end LeanVM.Ram.Decoder
