module

public import LeanVM.Ram.Extractor.CompiledUpTo
public import LeanVM.Protocol.Extraction.AS.Fast.ExtractL
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledLift
import LeanVM.Ram.Lang.Query

/-!
# The fast extractor compiled: the seed among the replay's paths

`AS/Fast/SeedPath.lean`: the paths' inputs indexed (`inpIndexD`) and the walk along the bytes the
seed hashes (`walkD`); the seed (`seedPD`, `AS/Fast/ExtractL.lean`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile inpIndexDC measure fun j _ ↦ j := inpIndexD

ram_compile walkDC measure fun _ k _ _ ↦ k := walkD

ram_compile seedPDC := seedPD

end

end LeanVM.Ram.Extractor
