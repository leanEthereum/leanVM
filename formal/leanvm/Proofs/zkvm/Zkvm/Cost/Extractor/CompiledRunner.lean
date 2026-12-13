module

public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Extractor.CompiledTransforms
public import Zkvm.Cost.Extractor.CompiledTranscript
import Zkvm.Cost.Extractor.Rewrites
import Cost.Compiler
import Zkvm.Cost.Extractor.CompiledWords
import Zkvm.Cost.Extractor.CompiledDescent

/-!
# The fast extractor compiled: the candidate run

`AgreementSet/Fast/Runner.lean`: the address tables in the dictionary, then the halting loop
(`candidateD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile powTableDC measure fun _ _ n _ _ ↦ n := powTableD

ram_compile execDC := execD

ram_compile haltLoopDC measure fun _ _ _ _ _ _ fuel _ _ ↦ fuel := haltLoopD

ram_compile candidateDC := candidateD

end

end LeanVM.Ram.Extractor
