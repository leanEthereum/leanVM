module

public import X86.Pilot.NC10RowLoopWalks
public meta import X86.Pilot.NC10RowLoopWalks

/-!
# `New_call_10`'s row: the trace row's head's walks

`w129`: region 1 the table byte, 2 `self`, 3 and 5 the `row_len` switch tables at the table, 4 the table's trace rows
(`Vec<u32>`), 6 `r[0..2]`, 7 `g(pc)`; `w157`: region 1 `g(fp)`, 2 the row's first two slots, 3 the `opEnd` switch
table at the table, 4 `self`. Cut at 157: `g(pc)` and `g(fp)` may be one word.
-/

namespace X86.Pilot.NC10RowHeadWalks

open X86.Sym X86.Code.F.New_call_f142c997 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks X86.Pilot.NC10RowLoopWalks

@[expose] public section

/-- The table, zero-extended. -/
def tabS : Sym := .un (.zext .W8) .W32 (.load 1 0 1)

/-- Walk `w129` from directive 129. -/
def S129 : SState := (((((((init [392, 1, 32, 1, 24, 1, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 208 8) 1
    0).withAlias (.load 0 8 8) 2 0).withAlias (.bin .add .W64 tabS (.label (swL ""))) 3 0).withAlias
    (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.bin .add .W64 tabS (.bin .mul .W64 tabS (.lit 2))) (.lit 8))) 4
    0).withAlias (.bin .add .W64 tabS (.label (swL ".803"))) 5 0).withAlias (.bin .add .W64 (.load 4 8 8) (.bin .mul
    .W64 (.bin .mul .W64 (.reg .r15) (.un (.zext .W8) .W32 (.load 3 0 1))) (.lit 4))) 6 0).withAlias (.bin .add .W64
    (.load 2 16 8) (.bin .mul .W64 (.load 6 0 4) (.lit 8))) 7 0
/-- Walk `w157` from directive 157. -/
def S157 : SState := ((((init [392, 8, 16, 1, 40] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r9) (.bin .mul
    .W64 (.reg .rax) (.lit 8))) 1 0).withAlias (.reg .r13) 2 0).withAlias (.bin .add .W64 (.reg .rcx)
    (.label (swL ".804"))) 3 0).withAlias (.load 0 8 8) 4 0

sym_walk w129 := run code jumps rcuts 129 S129
sym_walk w157 := run code jumps rcuts 157 S157

end

end X86.Pilot.NC10RowHeadWalks
