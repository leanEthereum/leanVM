module

public import LeanVM.Ram.Extractor.CompiledTransforms
public import LeanVM.Protocol.Whir.Fast.Erasure
public import LeanVM.Protocol.Whir.Sound.StackA
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledWords

/-!
# The fast extractor compiled: the descent

`Protocol/Whir/Fast/`'s erasure decoding on subsets (`erasureDecWith`) and the stack's lanes
(`stackA`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Protocol.Whir.Fast.firstNear := fun _ _ _ _ _ _ _ r ↦ r

ram_compile erasureDecWithC := erasureDecWith

ram_compile stackAC := stackA

end

end LeanVM.Ram.Extractor
