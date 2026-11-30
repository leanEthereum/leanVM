module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_10801be7
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.New_call_10801be7
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walk to the bytecode counters' dispatch (directive 708)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), region 1 the windows' first four
entries (`Wp`, the frame's word 56). `wC0` from 708 (RBX the closure, R12 1, R13 the views, R14 `g_powers`' vector,
as `At708` has them) to `dispatch(len, New_call_11, &closure)`: the closure `(&(&gpow, &trace), ptr, 1, len, len)` at
frame 264, the captures at 432.
-/

namespace X86.Pilot.LayoutBuildCnWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

@[expose] public section

def SC : SState := (init [760, 64] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 272), (.r12, .lit 1), (.r13, .ptr 0 440),
  (.r14, .ptr 0 376)]).withAlias (.load 0 64 8) 1 0

/-- The cells' dispatch: the `callq` at 707 alone. -/
def SE : SState := init [760] [(.rsp, .ptr 0 8)]
end

end X86.Pilot.LayoutBuildCnWalks
