module

public import X86.Auto.FRCuts
public import X86.Auto.Leaf
public import X86.Auto.Outer
public meta import X86.Auto.FRCuts
public meta import X86.Sym

/-!
# `fold_reduce` for `find_first`: the walks and every edge, decided

Walks stop at the loop's head, the join (`.L_5`) and the loop's exit (`.L_6`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

/-- The stops: the head, the join, the exit. -/
def stF : List Nat := [cH.i, cJ.i, cX.i]

auto_walk wE := run code jumps stF 0 cE.toCut2.S
auto_walk wB := run code jumps stF cB.i cB.toCut2.S
auto_walk wS := run code jumps stF cS.i cS.toCut2.S
auto_walk wJ := run code jumps stF cJ.i cJ.toCut2.S
auto_walk wX := run code jumps stF cX.i cX.toCut2.S
auto_walk wF := run code jumps stF cF.i cF.toCut2.S

/-- The header `map_collect` writes. -/
def hdr : List (Nat × Nat × Nat) := [(0, 40, 64)]
def resW : List (Nat × Nat × Nat) := [(0, 48, 19), (0, 56, 20), (0, 40, 21)]
def initH : List (Nat × Sym) := [(22, .var 19), (23, .lit 0), (24, .var 14)]
def orX : Sym := .bin .or .W64 (.var 23) (.load 1 0 8)

theorem callOk : callOkO [] 112 [] resW cE cC wE.S0 hdr = true := by decide +kernel
theorem headOk : nextOkH initH cB cH wB.S1 = true := by decide +kernel
theorem slotOk : carveOk cH cS 25 16 0 (.var 22) = true := by decide +kernel
theorem joinOk0 : nextOkH [] cS cJ wS.S0 = true := by decide +kernel
theorem joinOk1 : nextOkH [] cS cJ wS.S1 = true := by decide +kernel
theorem backOk : nextOkH [] cJ cH wJ.S0 = true := by decide +kernel
theorem exitOk : nextOkH [(27, orX)] cJ cX wJ.S0 = true := by decide +kernel
theorem freeOk : freeOk2H [] [] [] cX cF wX.S1 (limOf wX.S1) [] = true := by decide +kernel
theorem retOkF : retOk 112 cF wF.S0 (.var 16) = true := by decide +kernel

end

end X86.Auto.FR
