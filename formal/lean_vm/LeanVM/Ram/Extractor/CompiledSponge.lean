module

public import LeanVM.Ram.Extractor.CompiledKeccak

/-!
# The fast extractor compiled: the bytecode's words

`AS/Fast/Sponge.lean`'s bytecode words (`bytecodeWordsF`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile bytecodeWordsFC := bytecodeWordsF

end

end LeanVM.Ram.Extractor
