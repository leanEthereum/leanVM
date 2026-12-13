module

public import Zkvm.Cost.Extractor.CompiledTranscript
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Cost.Compiler

/-!
# The fast extractor compiled: the committed words

`AgreementSet/Fast/Words.lean`: every root's leaves inverted through the transcript's index, then its word
column by column (`wordsGoD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile wordsGoDC measure fun _ _ _ _ xs ↦ xs.length := wordsGoD

end

end LeanVM.Ram.Extractor
