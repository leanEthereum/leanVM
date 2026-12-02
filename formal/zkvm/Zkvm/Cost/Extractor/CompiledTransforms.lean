module

public import Zkvm.Cost.Extractor.CompiledWords
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the transforms

`Pcs/Whir/Fast/`'s tables (`hatTable`, `derivConsts`) and transforms: evaluation on the
domain and interpolation in the novel basis, the derivative, the locator's values by the
Walsh-Hadamard transforms, the final polynomial on the domain and the step up.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile hatTableC := Pcs.Prover.hatTable

ram_compile derivConstsC := derivConsts

ram_compile evalOnC := evalOn

ram_compile interpC := interp

ram_compile novelDerivC := novelDeriv

ram_compile locWhtC := locWht

ram_compile polyDomC := polyDom

ram_compile upAtFC := upAtF

end

end LeanVM.Ram.Extractor
