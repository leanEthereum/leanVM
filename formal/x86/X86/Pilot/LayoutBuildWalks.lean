module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# The first walks of `cpu::layout::build` (`Layout_build`)

Region 0 is the stack, 760 bytes up to the return address's end: a call's return slot at 0, the frame from 8 (frame
offset `o` at `o + 8`), the pushes from 704, the return address at 752. Region 1 the execution's 248 bytes, region 2
the program's 24. `wE` runs from the entry to block 6 (`g_powers`' count zero), to `malloc` or to the count's trap;
`wM` from `malloc`'s return to block 6 or to the null trap.
-/

namespace X86.Pilot.LayoutBuildWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def S0 : SState := init [760, 248, 24] [(.rsp, .ptr 0 752), (.rdx, .ptr 1 0), (.rsi, .ptr 2 0)]
sym_walk wE := run code jumps [35] 0 S0
def SM : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wM := run code jumps [35] 28 SM

/-- `mem_used`, `prog.len()`, `trace.counts`. -/
def muS : Sym := .load 1 240 8
def plS : Sym := .load 2 16 8
def ctS : Sym := .load 1 224 8
/-- `cmova`: the larger of `mem_used` and `prog.len()`; `cmovbe`: the larger of that and `counts`. -/
def m1S : Sym := .ite (.and (.not (.cmp .ult .W64 muS plS)) (.not (.cmp .eq .W64 muS plS))) muS plS
def gS : Sym := .ite (.or (.cmp .ult .W64 m1S ctS) (.cmp .eq .W64 m1S ctS)) ctS m1S

/-- The count's check, the zero test. -/
def trapC : SBool := .not (.cmp .ult .W64 gS (.lit 4294967297))
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 gS gS) (.lit 0)

/-- The frame's words after the entry: the program (24), `cells` (600), the pushes, the return address. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 24 8 == .ptr 2 0 && loadSym S.mem 0 600 8 == .load 1 24 8 &&
    loadSym S.mem 0 704 8 == .reg .rbx && loadSym S.mem 0 712 8 == .reg .r12 &&
    loadSym S.mem 0 720 8 == .reg .r13 && loadSym S.mem 0 728 8 == .reg .r14 &&
    loadSym S.mem 0 736 8 == .reg .r15 && loadSym S.mem 0 744 8 == .reg .rbp &&
    loadSym S.mem 0 752 8 == .load 0 752 8

theorem wE_ok : (wE.S1.reg .rax == some (.lit 8) && wE.S1.reg .rdi == some (.lit 0) && wE.S1.reg .rbx == some gS &&
    wE.S1.reg .r13 == some (.reg .rcx) && wE.S1.reg .r14 == some (.ptr 1 0) && wE.S1.reg .r15 == some (.reg .rdi) &&
    wE.S1.reg .rsp == some (.ptr 0 8) && frameOk wE.S1 &&
    writesWithin wE.S1 [(0, 24, 32), (0, 600, 608), (0, 704, 752)] &&
    wE.S1.regions == [760, 248, 24] &&
    wE.S2.reg .rdi == some (.bin .mul .W64 gS (.lit 8)) && wE.S2.reg .rbx == some gS &&
    wE.S2.reg .r13 == some (.reg .rcx) && wE.S2.reg .r14 == some (.ptr 1 0) && wE.S2.reg .r15 == some (.reg .rdi) &&
    wE.S2.reg .rsp == some (.ptr 0 0) && frameOk wE.S2 &&
    writesWithin wE.S2 [(0, 0, 8), (0, 24, 32), (0, 600, 608), (0, 704, 752)] &&
    wE.S2.regions == [760, 248, 24]) = true := by
  decide +kernel

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wM_ok : (wM.S0.reg .rdi == some (.reg .rbx) && wM.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wM.S0 [.rax, .rbx, .r13, .r14, .r15] && wM.S0.mem == [] && wM.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildWalks
