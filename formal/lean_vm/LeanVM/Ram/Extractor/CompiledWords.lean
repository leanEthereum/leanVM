module

public import LeanVM.Ram.Extractor.CompiledTranscript
public import LeanVM.Protocol.Extraction.AS.Fast.Words
import LeanVM.Ram.Compiler

/-!
# The fast extractor compiled: the committed words

`AS/Fast/Words.lean`: every root's leaves inverted through the transcript's index, then its word
column by column (`wordsGoD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile wordsGoDC measure fun _ _ _ _ xs ↦ xs.length := wordsGoD

end

end LeanVM.Ram.Extractor
