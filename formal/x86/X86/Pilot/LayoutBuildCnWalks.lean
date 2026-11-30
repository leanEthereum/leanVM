module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_11
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_11
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walk to the bytecode counters' dispatch (directive 708)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), region 1 the windows' first four
entries (`Wp`, the frame's word 56). `wC0` from 708 (RBX the closure, R12 1, R13 the views, R14 `g_powers`' vector,
as `At708` has them) to `dispatch(len, New_call_11, &closure)`: the closure `(&(&gpow, &trace), ptr, 1, len, len)` at
frame 264, the captures at 432.
-/

namespace X86.Pilot.LayoutBuildCnWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SC : SState := (init [760, 64] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 272), (.r12, .lit 1), (.r13, .ptr 0 440),
  (.r14, .ptr 0 376)]).withAlias (.load 0 64 8) 1 0

sym_walk wC0 := run code jumps [] 708 SC

/-- The cells' dispatch: the `callq` at 707 alone. -/
def SE : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wE0 := run code jumps [] 707 SE

theorem wE0_ok : (wE0.S0.reg .rsp == some (.ptr 0 0) && loadSym wE0.S0.mem 0 0 8 == .retAddr &&
    writesWithin wE0.S0 [(0, 0, 8)] && wE0.S0.regions == [760] &&
    ([.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg64).all
      fun q => wE0.S0.reg q == some (.reg q)) = true := by
  decide +kernel

theorem wC0_ok : (wC0.S0.reg .rsp == some (.ptr 0 0) && wC0.S0.reg .rdx == some (.ptr 0 272) &&
    wC0.S0.reg .rdi == some (.load 1 56 8) &&
    wC0.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_11.sym)) &&
    wC0.S0.reg .r12 == some (.lit 1) && wC0.S0.reg .r15 == some (.load 0 64 8) &&
    loadSym wC0.S0.mem 0 0 8 == .retAddr && loadSym wC0.S0.mem 0 272 8 == .ptr 0 440 &&
    loadSym wC0.S0.mem 0 280 8 == .load 1 48 8 && loadSym wC0.S0.mem 0 288 8 == .lit 1 &&
    loadSym wC0.S0.mem 0 296 8 == .load 1 56 8 && loadSym wC0.S0.mem 0 304 8 == .load 1 56 8 &&
    loadSym wC0.S0.mem 0 440 8 == .ptr 0 376 && loadSym wC0.S0.mem 0 448 8 == .load 0 216 8 &&
    writesWithin wC0.S0 [(0, 0, 8), (0, 272, 312), (0, 440, 456)] && wC0.S0.regions == [760, 64]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildCnWalks
