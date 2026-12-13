module

public import Zkvm.Cost.Extractor.CompiledTransforms
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Pcs.Whir.Fast.Erasure
public import Pcs.Whir.Sound.StackA
import Cost.Compiler
import Zkvm.Cost.Extractor.CompiledWords

/-!
# The fast extractor compiled: the descent

`Protocol/Whir/Fast/`'s erasure decoding on subsets (`erasureDecWith`) and the stack's lanes
(`stackA`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure Pcs.Whir.Fast.firstNear := fun _ _ _ _ _ _ _ r ↦ r

ram_compile erasureDecWithC := erasureDecWith

ram_compile stackAC := stackA

end

end LeanVM.Ram.Extractor
