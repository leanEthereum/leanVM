module

public import Zkvm.Extraction.AgreementSet.Lift
public import Zkvm.Cost.Extractor.CompiledTransforms
public import Zkvm.Cost.Extractor.CompiledWords
import Cost.Compiler
public import Zkvm.Cost.Extractor.CompiledRunner
import Zkvm.Cost.Extractor.CompiledDescent

/-!
# The fast extractor compiled: the descent with lifted rounds

`Extraction/AgreementSet/Lift.lean`'s fast descent whose first `kn` rounds are known
(`descTraceFL`): the start lifted past each level's unknown rounds (`liftsA`), the known ones
decoded level by level (`descRevF`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Protocol Pcs.Whir.Sound Pcs.Whir.Fast

@[expose] public section

ram_compile descTraceFLC measure fun _ _ _ _ _ _ tr _ ↦ sizeOf tr := descTraceFL

end

end LeanVM.Ram.Extractor
