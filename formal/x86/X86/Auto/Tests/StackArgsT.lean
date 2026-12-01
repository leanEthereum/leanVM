module

public import X86.Auto.StackArgs
public import X86.Auto.RoundCuts

/-! Frozen tests: stack arguments as a region (`entryCutS`, `Skel.stack`/`startS`, `stackAl`) against `Round_2cec2052`'s
hand-written entry and walk starts. -/

namespace X86.Auto.Tests.StackArgsT

open X86 X86.Sym X86.Cfg X86.Auto X86.Auto.Rnd X86.Code.F.Round_2cec2052

example : stackAl 112 2 3 = stkAl := by decide

example : Skel.cutEq (entryCutS code jumps 112 regs 18 3 [jL3, jL5, jS]) cE = true := by decide +kernel

/-- A cut keeping the arguments' region (Round's first call return) starts with them reachable. -/
example : ({ sk with stack := some (18, 3) } : Skel).startS cE = wSA cE.toCut2.S := by decide +kernel

end X86.Auto.Tests.StackArgsT
