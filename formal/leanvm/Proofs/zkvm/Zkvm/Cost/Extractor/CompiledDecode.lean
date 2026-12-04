module

public import Zkvm.Cost.Extractor.CompiledSponge
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the sizes' and the body's decoders

`AgreementSet/Lite.lean`'s decoders of the announced sizes (`decSizesL`) and of the opening's trace
(`decBodyL`), and the body's skeleton (`skBodyL`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Protocol.EndToEnd.Sound.skLevels := fun _ _ ls ↦ ls.length
ram_measure LeanVM.Protocol.EndToEnd.Sound.decLevelsP := fun _ _ ls _ ↦ ls.length

ram_compile decSizesLC := decSizesL

ram_compile skBodyLC := skBodyL

ram_compile decBodyLC := decBodyL

end

end LeanVM.Ram.Extractor
