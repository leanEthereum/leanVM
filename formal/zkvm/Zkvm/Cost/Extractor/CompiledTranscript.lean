module

public import Zkvm.Cost.Extractor.CompiledDecode
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the transcript's index

`AgreementSet/Fast/{Replay,Preimage}.lean`: the replay of the transcript with its paths in the dictionary,
then the index of their evaluations (`transcriptIndexD`), and the preimage lookup (`preimageInD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile transcriptIndexDC := transcriptIndexD

ram_compile preimageInDC := preimageInD

end

end LeanVM.Ram.Extractor
