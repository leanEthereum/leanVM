module

public import Zkvm.Cost.Extractor.CompiledUpTo
public import Zkvm.Extraction.AgreementSet.Fast.HashIndex
import Cost.Compiler
import Zkvm.Cost.Extractor.CompiledLift
import Cost.Lang.Query
import Snark.Sponge.KeccakHash

/-!
# The fast extractor compiled: the bytecode's hash on its own table

`AgreementSet/Fast/HashIndex.lean`: a query into table `tagHash` (`fwdHStepD`) and the seed whose hash reads
it (`seedHD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash Snark.KeccakHash LeanVM.Protocol.Verifier Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile fwdHStepDC := fwdHStepD

ram_compile seedHDC := seedHD

end

end LeanVM.Ram.Extractor
