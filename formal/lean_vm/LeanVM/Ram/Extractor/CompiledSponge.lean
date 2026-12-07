module

public import LeanVM.Ram.Extractor.CompiledKeccak
public import LeanVM.Protocol.Extraction.AS.Fast.Sponge
import LeanVM.Ram.Extractor.Lib
import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler

/-!
# The fast extractor compiled: the bytecode's words

`AS/Fast/Sponge.lean`'s bytecode words (`bytecodeWordsF`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile bytecodeWordsFC := bytecodeWordsF

end

end LeanVM.Ram.Extractor
