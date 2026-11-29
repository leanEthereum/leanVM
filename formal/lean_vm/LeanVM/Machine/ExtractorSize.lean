module

public import LeanVM.Cost.AS.ProgramSize
public import LeanVM.Machine.Simulate

/-!
# The translated extractor program: covered, and its size, by evaluation

A firewall, as `Cost/AS/ProgramSize.lean`: the kernel evaluations over the compiled agreement-set
extractor, in a module of their own. The translation covers it (`asProgram_supported`: no
`arrayExtract`, literals without closures), and its translation's size is the program's, what its
bodies' translations add and the helpers' and dispatchers' (`size_translate`).
-/

namespace LeanVM.Machine

open LeanVM.Cost LeanVM.Cost.AS

public section

theorem asProgram_supported : Supported compiledASExtractor := by
  unfold Supported; decide +kernel

theorem asProgram_extraSize : (compiledASExtractor.toList.map extraSize).sum = 2528 := by
  decide +kernel

theorem asProgram_dispatchSize :
    ((Layout.ofProgram compiledASExtractor).arities.map fun n ↦
      ((Layout.ofProgram compiledASExtractor).keys.map fun k ↦ k.2 + n + 1).sum + 2).sum = 1754 := by
  decide +kernel

/-- **The translated extractor's size**: at most `29535`. -/
theorem translate_asProgram_size_le : (translate compiledASExtractor).size ≤ 29535 := by
  have h := size_translate compiledASExtractor
  have h1 := asProgram_extraSize
  have h2 := asProgram_dispatchSize
  have h3 := asProgram_size_le
  omega

end

end LeanVM.Machine
