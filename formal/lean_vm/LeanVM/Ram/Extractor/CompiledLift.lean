module

public import LeanVM.Protocol.Extraction.AS.Lift
public import LeanVM.Ram.Extractor.CompiledTransforms
public import LeanVM.Ram.Extractor.CompiledWords
import LeanVM.Ram.Compiler
public import LeanVM.Ram.Extractor.CompiledRunner
import LeanVM.Ram.Extractor.CompiledDescent

/-!
# The fast extractor compiled: the descent with lifted rounds

`Protocol/Extraction/AS/Lift.lean`'s fast descent whose first `kn` rounds are known
(`descTraceFL`): the start lifted past each level's unknown rounds (`liftsA`), the known ones
decoded level by level (`descRevF`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Fast

@[expose] public section

ram_compile descTraceFLC measure fun _ _ _ _ _ _ tr _ ↦ sizeOf tr := descTraceFL

end

end LeanVM.Ram.Extractor
