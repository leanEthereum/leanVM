module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_390ccfe5
public import X86.Code.F.New_call_02b4ebba
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.New_call_390ccfe5
public meta import X86.Code.F.New_call_02b4ebba
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks to the first two dispatches

Region 0 is the stack as in `LayoutBuildWalks` (frame offset `o` at `o + 8`). `wG` from block 6 to `dispatch(count,
New_call_40, &[G])` (the closure at frame offset 264, `g_powers`' vector at 368); `wF` from block 13 to
`dispatch(len, New_call_21, &[&0, Q])` (the closure at 264, the value at 432).
-/

namespace X86.Pilot.LayoutBuildDWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

@[expose] public section

def SD : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wG := run code jumps [43] 35 SD
sym_walk wF := run code jumps [77] 68 SD

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

end

end X86.Pilot.LayoutBuildDWalks
