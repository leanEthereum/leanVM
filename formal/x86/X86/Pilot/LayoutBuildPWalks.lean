module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walk of a turn's head (directive 314 to `Table::padding`)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`); RAX is the table `t`, bounded by 6,
so the table order's byte (frame `152 + t`) and the two tables' words (`GLOBAL_COLUMN_BASES` in region 1,
`TABLE_WIDTHS` in region 2) and `taus[t]`'s byte (the layout, region 3) are indexed loads.
-/

namespace X86.Pilot.LayoutBuildPWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def S314 : SState := init [760, 48, 48, 208] [(.rsp, .ptr 0 8)]
  [(".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8", 1), (".Lanon.3825c34f5a8ce124acc549245dc313b3.9", 2)]
  [(.reg .rax, 6)] [(.reg .r13, 3, 0)]

sym_walk wP := run code jumps [347] 314 S314

/-- The table's base and width, its byte (from the order), its height, `skip`'s ends. -/
def bS : Sym := .loadx 1 0 (.bin .mul .W64 (.reg .rax) (.lit 8)) 8
def nS : Sym := .loadx 2 0 (.bin .mul .W64 (.reg .rax) (.lit 8)) 8
def tS : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.loadx 0 160 (.reg .rax) 1)))
def hS : Sym := .bin .shl .W64 (.reg .rdi) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8
  (.loadx 3 112 (.bin .mul .W64 (.reg .rax) (.lit 8)) 1)))
def sS : Sym := .ite (.cmp .eq .W8 tS (.lit 5)) (.reg .r8) (.lit 0)
def eS : Sym := .ite (.cmp .eq .W8 tS (.lit 5)) (.reg .r9) (.lit 0)
def wS : Sym := .bin .add .W64 (.load 0 64 8) (.bin .shl .W64 bS (.lit 4))

theorem wP_ok : (wP.S2.reg .r13 == some (.reg .r13) && wP.S2.reg .rax == some hS && wP.S2.reg .rbx == some tS &&
    wP.S2.reg .rsi == some tS && wP.S2.reg .rdi == some (.ptr 0 400) && wP.S2.reg .rbp == some sS &&
    wP.S2.reg .r12 == some eS && wP.S2.reg .r14 == some (.lit 0) && wP.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym wP.S2.mem 0 0 8 == .retAddr && loadSym wP.S2.mem 0 256 8 == eS && loadSym wP.S2.mem 0 248 8 == sS &&
    loadSym wP.S2.mem 0 128 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 tS) && loadSym wP.S2.mem 0 56 8 == wS &&
    loadSym wP.S2.mem 0 104 8 == hS && loadSym wP.S2.mem 0 80 8 == nS &&
    loadSym wP.S2.mem 0 168 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym wP.S2.mem 0 552 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    writesWithin wP.S2 [(0, 0, 8), (0, 56, 64), (0, 80, 88), (0, 104, 112), (0, 128, 129), (0, 144, 152),
      (0, 168, 176), (0, 248, 264), (0, 552, 560)] && findWrite 0 128 wP.S2.mem == some (.un .trunc .W8 tS, 0) &&
    wP.S2.regions == [760, 48, 48, 208]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildPWalks
