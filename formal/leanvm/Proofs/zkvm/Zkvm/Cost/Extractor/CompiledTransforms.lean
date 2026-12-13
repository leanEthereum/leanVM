module

public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Extractor.CompiledDecode
public import Pcs.Whir.Fast.LocatorWht
public import Pcs.Whir.Fast.Derivative
public import Pcs.Whir.Fast.Additive
import Cost.Compiler
import Zkvm.Cost.Extractor.CompiledWords

/-!
# The fast extractor compiled: the transforms

`Pcs/Whir/Fast/`'s tables (`hatTable`, `derivConsts`) and transforms: evaluation on the
domain and interpolation in the novel basis, the derivative, the locator's values by the
Walsh-Hadamard transforms, the final polynomial on the domain and the step up.
-/

namespace LeanVM.Ram.Extractor

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure K.powTwoPow := fun _ k ↦ k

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
