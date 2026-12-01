module

public import LeanVM.Ram.Extractor.CompiledSponge

/-!
# The fast extractor compiled: the committed words

`AS/Fast/Words.lean`: the store's preimages (`graphPreimage`), a leaf (`leafOfD`), every root's
leaves inverted through them (`leavesGo`), then its word column by column (`wordsGoD`), each
compiled on its own.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile graphPreimageC := graphPreimage

ram_compile leafOfDC := leafOfD

ram_compile leavesGoC measure fun _ _ h _ _ ↦ h := leavesGo

ram_compile wordsGoDC measure fun _ _ _ _ xs ↦ xs.length := wordsGoD

end

end LeanVM.Ram.Extractor
