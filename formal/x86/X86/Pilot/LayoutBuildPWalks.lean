module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walk of a turn's head (directive 314 to `Table::padding`)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`); RAX is the table `t`, bounded by 6,
so the table order's byte (frame `152 + t`) and the two tables' words (`GLOBAL_COLUMN_BASES` in region 1,
`TABLE_WIDTHS` in region 2) and `taus[t]`'s byte (the layout, region 3) are indexed loads.
-/

namespace X86.Pilot.LayoutBuildPWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

@[expose] public section

def S314 : SState := init [760, 48, 48, 208] [(.rsp, .ptr 0 8)]
  [(".Lanon.d6ef6121ece7", 1), (".Lanon.c5805368d20d", 2)]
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

end

end X86.Pilot.LayoutBuildPWalks
