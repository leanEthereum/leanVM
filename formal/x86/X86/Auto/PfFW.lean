module

public import X86.Auto.PfFInv

public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the remaining walks and edge decisions

The walks from the push's return to the first reload (`vP`) and from the carved `c` word to the reload of `idx`'s
pointer (`vC`), the carves of the block and the two words, and the edges they end in.
-/

namespace X86.Auto.PfFC

open X86 X86.Sym X86.Cfg X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

auto_walk vP := run code jumps sk.stops cD.i (alS 4 cD.toCut2.S)
auto_walk vC := run code jumps sk.stops cC.i (alS 4 cC.toCut2.S)

theorem okCB : carveOk cM cB 27 32 4 (.var 26) = true := by decide +kernel
theorem okCC : carveOk cR cC 24 8 3 (.var 23) = true := by decide +kernel
/-- The named values the turn keeps. -/
def σR : List (Nat × Sym) := Skel.idσ [18, 21, 22, 23, 19, 28, 29, 30, 31, 32]

theorem okR : nextOkHD σR cD cR vP.S0 = true := by decide +kernel
theorem okR2 : nextOkHD σR cC cR2 vC.S0 = true := by decide +kernel
theorem okCI : carveOk cR2 cI 25 8 2 (.var 22) = true := by decide +kernel

end

end X86.Auto.PfFC
