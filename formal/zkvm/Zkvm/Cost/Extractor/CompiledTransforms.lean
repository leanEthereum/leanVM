module

public import Zkvm.Cost.Extractor.CompiledWords
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the transforms

`Protocol/Whir/Fast/`'s tables (`hatTable`, `derivConsts`) and transforms: evaluation on the
domain and interpolation in the novel basis, products, the derivative, the locator's product
tree, the final polynomial on the domain and the step up.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile hatTableC := LeanVM.Prover.hatTable

ram_compile derivConstsC := derivConsts

ram_compile evalOnC := evalOn

ram_compile interpC := interp

ram_compile novelDerivC := novelDeriv

ram_compile locatorC := locator

ram_compile polyDomC := polyDom

ram_compile upAtFC := upAtF

end

end LeanVM.Ram.Extractor
