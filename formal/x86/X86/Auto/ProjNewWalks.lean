module

public import X86.Auto.ProjNewCuts
public import X86.Auto.Leaf
public import X86.Auto.Frame
public import X86.Auto.Outer
public import X86.Auto.Align
public meta import X86.Auto.ProjNewCuts
public meta import X86.Sym

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Code.F.New_354f5ef1

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S
auto_walk w4 := run code jumps sk.stops c4.i c4.toCut2.S
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w6 := run code jumps sk.stops c6.i c6.toCut2.S
auto_walk w7 := run code jumps sk.stops c7.i c7.toCut2.S

/-- The value `rbx` holds after the first call, read once from `terms`. -/
def born30 : List (Nat × Sym) := [(30, .load 2 64 8)]
def idN : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 23, 30]

theorem okFE : callOkO [] 96 [] [] cE c1 wE.S0 [(1, 520, 544)] = true := by decide +kernel
theorem okEmpty : nextOkH born30 c1 c3 w1.S0 = true := by decide +kernel
theorem okPm : callOk2H born30 [(.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1) (limOf w1.S1)
    [(0, 16, 24)] = true := by decide +kernel
theorem okJoin : nextOkH idN c2 c4 w2.S1 = true := by decide +kernel
theorem okRet3 : retOkW 96 c3 w3.S0 (.var 16) [1] = true := by decide +kernel
theorem okLoop : nextOkH ((24, .var 30) :: idN) c4 c5 w4.S1 = true := by decide +kernel
theorem okCarve : carveOk c5 c6 26 3136 0 runX = true := by decide +kernel
theorem okMs : callOkL 96 c6 c7 w6.S0 [(0, 0, 8), (3, 1056, 3120)] = true := by decide +kernel
theorem okBack : nextOkH idN c7 c5 w7.S0 = true := by decide +kernel
theorem okRet7 : retOkW 96 c7 w7.S1 (.var 16) [1] = true := by decide +kernel

end

end X86.Auto.ProjNew
