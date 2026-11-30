module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_7
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_7
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks to `run_blocks`' dispatch (directive 722)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), region 1 the windows' first five
entries (`Wp`, R15 at 722). `wF0` from 722 (R12 1): `n_log = 64 - lzcnt(max(nrows, 512) - 1)` (`nlS`), its three
checks (leaves 0 to 2), the shape words, the inputs at 432, `keep` at 240, `held` (`hS`); `held = 0` to 780 (leaf 3)
or `malloc(24 held)` (leaf 4); `wF1` from 761: the null check, the closure, to 780.
-/

namespace X86.Pilot.LayoutBuildFnWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SF : SState := init [760, 80] [(.rsp, .ptr 0 8), (.r12, .lit 1), (.r15, .ptr 1 0)]
def SG : SState := init [760] [(.rsp, .ptr 0 8)]

sym_walk wF0 := run code jumps [780] 722 SF
sym_walk wF1 := run code jumps [780] 761 SG

/-- `max(nrows, 512)`, `n_log`, `1 << n_log`, `ceil(nrows / 512)`, `held`. -/
def mxS : Sym := .ite (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)
def lzS : Sym := .un .lzcnt .W64 (.bin .sub .W64 mxS (.lit 1))
def nlS : Sym := .bin .sub .W64 (.lit 64) lzS
def p2S : Sym := .bin .shl .W64 (.lit 1) nlS
def wS : Sym := .bin .shr .W64 (.bin .add .W64 (.load 0 40 8) (.lit 511)) (.lit 9)
def hS : Sym := .bin .add .W64 wS (.ite (.cmp .ult .W64 wS (.bin .shr .W64 p2S (.lit 9))) (.lit 1) (.lit 0))

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wF0_ok : (wF0.S0.regions == [760, 80] && wF0.S1.regions == [760, 80] && wF0.S2.regions == [760, 80] &&
    wF0.S4.reg .rsp == some (.ptr 0 0) &&
    wF0.S4.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 hS (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 hS (.lit 8)) (.lit 2))) &&
    wF0.S4.reg .rbx == some hS && wF0.S4.reg .rbp == some (.load 1 72 8) && wF0.S4.reg .r12 == some p2S &&
    wF0.S4.reg .r13 == some (.load 1 64 8) && wF0.S4.reg .r15 == some nlS &&
    loadSym wF0.S4.mem 0 0 8 == .retAddr && loadSym wF0.S4.mem 0 248 1 == .lit 0 &&
    loadSym wF0.S4.mem 0 440 8 == .lit 0 && loadSym wF0.S4.mem 0 448 8 == .load 0 96 8 &&
    loadSym wF0.S4.mem 0 456 8 == .load 0 40 8 && loadSym wF0.S4.mem 0 400 8 == nlS &&
    loadSym wF0.S4.mem 0 408 8 == .lit 12 && loadSym wF0.S4.mem 0 416 8 == .lit 2 &&
    writesWithin wF0.S4 [(0, 0, 8), (0, 248, 249), (0, 400, 424), (0, 440, 464)] &&
    wF0.S4.regions == [760, 80]) = true := by
  decide +kernel

theorem wF1_ok : (keeps wF1.S1 [.rbx, .rbp, .r12, .r13, .r15] && wF1.S1.reg .rsp == some (.ptr 0 8) &&
    wF1.S1.reg .rdi == some (.reg .rbx) && wF1.S1.reg .rdx == some (.ptr 0 272) &&
    wF1.S1.reg .r14 == some (.ptr 0 272) &&
    wF1.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_7.sym)) &&
    loadSym wF1.S1.mem 0 144 8 == .reg .rbx && loadSym wF1.S1.mem 0 152 8 == .reg .rax &&
    loadSym wF1.S1.mem 0 272 8 == .ptr 0 408 && loadSym wF1.S1.mem 0 280 8 == .ptr 0 440 &&
    loadSym wF1.S1.mem 0 288 8 == .ptr 0 248 && loadSym wF1.S1.mem 0 296 8 == .reg .rax &&
    writesWithin wF1.S1 [(0, 144, 160), (0, 272, 304)] && wF1.S1.regions == [760] &&
    wF1.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildFnWalks
