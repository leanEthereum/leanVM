module

public import LeanVM.Ram.Extractor.CompiledSponge
public import LeanVM.Ram.Extractor.Lib
public import LeanVM.Ram.Library
public import LeanVM.Ram.Lang.InitLib
public import LeanVM.Protocol.Extraction.AS.Lite
import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler

/-!
# The fast extractor compiled: the sizes' and the body's decoders

`AS/Lite.lean`'s decoders of the announced sizes (`decSizesL`) and of the opening's trace
(`decBodyL`), and the body's skeleton (`skBodyL`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Protocol.EndToEnd.Sound.skLevels := fun _ _ _ ls ↦ ls.length
ram_measure LeanVM.Protocol.EndToEnd.Sound.decLevelsP := fun _ _ _ ls _ ↦ ls.length

ram_compile decSizesLC := decSizesL

ram_compile skBodyLC := skBodyL

ram_compile decBodyLC := decBodyL

end

end LeanVM.Ram.Extractor
