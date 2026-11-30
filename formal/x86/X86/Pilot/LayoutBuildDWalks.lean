module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_40
public import X86.Code.F.New_call_21
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_40
public meta import X86.Code.F.New_call_21
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks to the first two dispatches

Region 0 is the stack as in `LayoutBuildWalks` (frame offset `o` at `o + 8`). `wG` from block 6 to `dispatch(count,
New_call_40, &[G])` (the closure at frame offset 264, `g_powers`' vector at 368); `wF` from block 13 to
`dispatch(len, New_call_21, &[&0, Q])` (the closure at 264, the value at 432).
-/

namespace X86.Pilot.LayoutBuildDWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SD : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wG := run code jumps [43] 35 SD
sym_walk wF := run code jumps [77] 68 SD

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wG_ok : (wG.S0.reg .rdx == some (.ptr 0 272) &&
    wG.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_40.sym)) &&
    wG.S0.reg .rbp == some (.lit 9223372036854775800) && wG.S0.reg .rsp == some (.ptr 0 0) &&
    keeps wG.S0 [.rdi, .rbx, .r12, .r13, .r14, .r15] && loadSym wG.S0.mem 0 272 8 == .reg .rax &&
    loadSym wG.S0.mem 0 376 8 == .reg .rdi && loadSym wG.S0.mem 0 384 8 == .reg .rax &&
    writesWithin wG.S0 [(0, 0, 8), (0, 272, 280), (0, 376, 392)] && wG.S0.regions == [760]) = true := by
  decide +kernel

theorem wF_ok : (wF.S0.reg .rdx == some (.ptr 0 272) &&
    wF.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_21.sym)) &&
    wF.S0.reg .rdi == some (.reg .r12) && wF.S0.reg .rsp == some (.ptr 0 0) &&
    keeps wF.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym wF.S0.mem 0 72 8 == .reg .r14 &&
    loadSym wF.S0.mem 0 272 8 == .ptr 0 440 && loadSym wF.S0.mem 0 280 8 == .reg .rbp &&
    writesWithin wF.S0 [(0, 0, 8), (0, 72, 80), (0, 272, 288)] && wF.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildDWalks
