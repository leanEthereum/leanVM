module

public import Zkvm.Cost.Extractor.CompiledTransforms
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the descent

`Protocol/Whir/Fast/`'s erasure decoding on subsets (`erasureDecWith`) and the descent across
levels with it (`descTraceF`), and the stack's lanes (`stackA`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile erasureDecWithC := erasureDecWith

ram_compile descTraceFC measure fun _ _ _ _ _ tr _ ↦ sizeOf tr := descTraceF

ram_compile stackAC := stackA

end

end LeanVM.Ram.Extractor
