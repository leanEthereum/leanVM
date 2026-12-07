module

public import LeanVM.Ram.Extractor.CompiledDecode
public import LeanVM.Protocol.Whir.Fast.LocatorWht
public import LeanVM.Protocol.Whir.Fast.Derivative
public import LeanVM.Protocol.Whir.Fast.Additive
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledWords

/-!
# The fast extractor compiled: the transforms

`Protocol/Whir/Fast/`'s tables (`hatTable`, `derivConsts`) and transforms: evaluation on the
domain and interpolation in the novel basis, the derivative, the locator's values by the
Walsh-Hadamard transforms, the final polynomial on the domain and the step up.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure BF64.powTwoPow := fun _ k ↦ k

ram_compile hatTableC := LeanVM.Prover.hatTable

ram_compile derivConstsC := derivConsts

ram_compile evalOnC := evalOn

ram_compile interpC := interp

ram_compile novelDerivC := novelDeriv

ram_compile locWhtC := locWht

ram_compile polyDomC := polyDom

ram_compile upAtFC := upAtF

end

end LeanVM.Ram.Extractor
