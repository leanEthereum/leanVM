module

public import Zkvm.Cost.Extractor.CompiledDecode
public import Zkvm.Extraction.AgreementSet.Fast.Preimage
import Cost.Compiler

/-!
# The fast extractor compiled: the preimage lookup

`AgreementSet/Fast/Preimage.lean`'s lookup of a preimage in the index of the transcript's evaluations
(`preimageInD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile preimageInDC := preimageInD

end

end LeanVM.Ram.Extractor
