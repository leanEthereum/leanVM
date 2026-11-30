module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks to `run_blocks`' dispatch (directive 722)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), region 1 the windows' first five
entries (`Wp`, R15 at 722). `wF0` from 722 (R12 1): `n_log = 64 - lzcnt(max(nrows, 512) - 1)` (`nlS`), its three
checks (leaves 0 to 2), the shape words, the inputs at 432, `keep` at 240, `held` (`hS`); `held = 0` to 780 (leaf 3)
or `malloc(24 held)` (leaf 4); `wF1` from 761: the null check, the closure, to 780.
-/

namespace X86.Pilot.LayoutBuildFnWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

@[expose] public section

def SF : SState := init [760, 80] [(.rsp, .ptr 0 8), (.r12, .lit 1), (.r15, .ptr 1 0)]
def SG : SState := init [760] [(.rsp, .ptr 0 8)]

/-- `max(nrows, 512)`, `n_log`, `1 << n_log`, `ceil(nrows / 512)`, `held`. -/
def mxS : Sym := .ite (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)
def lzS : Sym := .un .lzcnt .W64 (.bin .sub .W64 mxS (.lit 1))
def nlS : Sym := .bin .sub .W64 (.lit 64) lzS
def p2S : Sym := .bin .shl .W64 (.lit 1) nlS
def wS : Sym := .bin .shr .W64 (.bin .add .W64 (.load 0 40 8) (.lit 511)) (.lit 9)
def hS : Sym := .bin .add .W64 wS (.ite (.cmp .ult .W64 wS (.bin .shr .W64 p2S (.lit 9))) (.lit 1) (.lit 0))

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

end

end X86.Pilot.LayoutBuildFnWalks
