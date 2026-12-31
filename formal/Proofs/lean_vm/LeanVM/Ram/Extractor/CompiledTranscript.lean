module

public import LeanVM.Ram.Extractor.CompiledDecode
public import LeanVM.Protocol.Extraction.AS.Fast.Preimage
import LeanVM.Ram.Compiler

/-!
# The fast extractor compiled: the preimage lookup

`AS/Fast/Preimage.lean`'s lookup of a preimage in the index of the transcript's evaluations
(`preimageInD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile preimageInDC := preimageInD

end

end LeanVM.Ram.Extractor
