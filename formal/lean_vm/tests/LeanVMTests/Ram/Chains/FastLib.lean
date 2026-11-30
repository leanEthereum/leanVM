import LeanVM.Ram.Library
import LeanVM.Cost.FastLib

/-!
# Tests: the fast extractor's registrations for `ram_compile`

The rewrites and measures of `Cost/FastLib.lean` and `Cost/CompPolyLib.lean` (`ram_rewrite`,
`ram_measure`), which the chains' tests compile through; their types' encodings are instances
already.
-/

namespace LeanVMTests.Ram.Chains

open LeanVM.Ram.Extractor LeanVM.Cost.FastLib LeanVM.Cost.CompPolyLib LeanVM.Extraction.Fast

ram_rewrite decideEqRegisters
ram_rewrite decideIsInK
ram_rewrite decideKeccakCells
ram_rewrite keccakOutputFlagsCases
ram_rewrite kToNatLane
ram_rewrite tablesLength
ram_rewrite tableWidthsLit
ram_rewrite globalColumnBasesLit
ram_rewrite keccakOutputColumnsLit
ram_rewrite columnKappasLit
ram_rewrite keccakSlotOfLit
ram_rewrite opcodeCodeLit
ram_measure searchIn := fun _ _ _ _ _ lo hi ↦ hi - lo
ram_measure mergeNewer := fun _ _ _ a b ↦ a.length + b.length
ram_measure findLane := fun _ _ lo hi ↦ hi - lo
ram_rewrite beqZero
ram_rewrite trim_addRaw_shared
ram_rewrite trim_mulRaw_shared
ram_rewrite trim_eq
ram_rewrite subMulMonomial_eq

end LeanVMTests.Ram.Chains
