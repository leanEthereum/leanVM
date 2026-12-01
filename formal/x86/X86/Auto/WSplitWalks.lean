module

public import X86.Auto.WSplitCuts
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.WSplitCuts
public meta import X86.Sym

/-!
# `split_stack`: the walks
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

auto_walk wH := run code jumps sk.stops cH.i cH.toCut2.S
auto_walk wA := run code jumps sk.stops cA.i cA.toCut2.S
auto_walk wC := run code jumps sk.stops cC.i cC.toCut2.S
auto_walk wO := run code jumps sk.stops cO.i cO.toCut2.S
auto_walk wP := run code jumps sk.stops cP.i cP.toCut2.S
auto_walk wB := run code jumps sk.stops cB.i cB.toCut2.S

/-- Every named value but `l` kept as it is. -/
def kσ (l : List Nat) : List (Nat × Sym) :=
  [18, 19, 20, 21, 22, 24, 26, 27, 28, 29].filterMap fun v => if l.contains v then none else some (v, .var v)

theorem allocOk : callOk2H named [(.rax, 19)] [] cH cA (relinE named cH.toCut cA.toCut wH.S1) (limOf wH.S1) [] =
    true := by decide +kernel
theorem allocFc : frameCall cH.toCut (relinE named cH.toCut cA.toCut wH.S1) 80 = true := by decide +kernel

def xP : Sym := .bin .add .W64 (.var 29) (.var 20)
def xB : Sym := .bin .add .W64 (.var 19) (.var 29)
def xC : Sym := .bin .add .W64 (.var 19) (.var 24)

theorem loopOk : nextOkH ((24, .lit 0) :: kσ [24]) cA cL wA.S1 = true := by decide +kernel
theorem caOk : carveOk cL cC 25 16 1 xC = true := by decide +kernel
theorem backLOk : nextOkH (kσ [24]) cC cL wC.S0 = true := by decide +kernel
theorem exitLOk : nextOkH ([(26, .var 21), (27, .var 22), (28, .lit 30)] ++ kσ [26, 27, 28]) cC cO wC.S1 = true := by
  decide +kernel
theorem innerOk : nextOkH ((29, .lit 0) :: kσ [29]) cO cI wO.S2 = true := by decide +kernel
theorem cpOk : carveOk cI cP 30 16 0 xP = true := by decide +kernel
theorem pSkip : nextOkH (kσ [29]) cP cI wP.S0 = true := by decide +kernel
theorem pLevel : nextOkH (kσ [28]) cP cO wP.S1 = true := by decide +kernel
theorem pRet : retOkW 80 cP wP.S2 (.var 16) [1] = true := by decide +kernel
theorem pStore : nextOkH (kσ []) cP cS wP.S3 = true := by decide +kernel
theorem cbOk : carveOk cS cB 31 16 1 xB = true := by decide +kernel
theorem bNext : nextOkH (kσ [29, 26, 27]) cB cI wB.S0 = true := by decide +kernel
theorem bLevel : nextOkH (kσ [28, 26, 27]) cB cO wB.S1 = true := by decide +kernel
theorem bRet : retOkW 80 cB wB.S2 (.var 16) [1] = true := by decide +kernel

end

end X86.Auto.WSplit
