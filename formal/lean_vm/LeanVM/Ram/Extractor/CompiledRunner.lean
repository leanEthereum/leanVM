module

public import LeanVM.Ram.Extractor.CompiledTransforms
public import LeanVM.Ram.Extractor.CompiledTranscript
import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledWords
import LeanVM.Ram.Extractor.CompiledDescent

/-!
# The fast extractor compiled: the candidate run

`AS/Fast/Runner.lean`: the address tables in the dictionary, then the halting loop
(`candidateD`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile powTableDC measure fun _ _ n _ _ ↦ n := powTableD

ram_compile readCellsDC measure fun _ _ _ _ _ _ cs ↦ cs.length := readCellsD

ram_compile cellsAgreeC measure fun _ _ _ _ cs ↦ cs.length := cellsAgree

ram_compile windowsAgreeC measure fun _ _ _ _ _ cs ↦ cs.length := windowsAgree

ram_compile keccakCellsOKC := keccakCellsOK

ram_compile execDC := execD

ram_compile haltLoopDC measure fun _ _ _ _ _ _ fuel _ _ ↦ fuel := haltLoopD

ram_compile candidateDC := candidateD

end

end LeanVM.Ram.Extractor
