module

public import LeanVM.Ram.Extractor.CompiledUpTo
public import LeanVM.Protocol.Extraction.AS.Fast.HashIndex
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledLift
import LeanVM.Ram.Lang.Query

/-!
# The fast extractor compiled: the bytecode's hash on its own table

`AS/Fast/HashIndex.lean`: a query into table `tagHash` (`fwdHStepD`) and the seed whose hash reads
it (`seedHD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile fwdHStepDC := fwdHStepD

ram_compile seedHDC := seedHD

end

end LeanVM.Ram.Extractor
