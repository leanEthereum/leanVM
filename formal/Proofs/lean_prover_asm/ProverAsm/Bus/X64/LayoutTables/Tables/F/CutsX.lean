module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsV
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsV
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab

/-!
# `tables`' phase F: the cuts of DEREF's `Table`

From `fDr` (the stores dropped, DEREF's `Flushes` at the frame's 200) the code copies the columns to the frame's
408, loads the column count (the frame's 864, the columns' length) and calls `malloc(24 · len)` for the padding
(`fTM`); past the null test (`fTB`) `memset` zeroes all but the last element (`fTS`), the last element
(`.LBB1172_271`, `fTL`) is zeroed by the leaf that writes the `Table` at the frame's 88 and reaches G's entry `gF`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives of DEREF's `Table`. -/
def cutsFX : List Nat := [2801, 2817, 2819, 2826, 2828, 2848]

/-- After `malloc(24 · len)`: RAX the block (ghost 48), R15 the column count, RBX the padding's bytes;
`handle_error` returns to 4282. -/
def fTM : Cut2 := cutG 2817 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 4282)

/-- The block nonzero; `memset` returns to 2826. -/
def fTB : Cut2 := cutG 2819 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 2826)

/-- After `memset` of the padding's first `len - 1` elements: R14 the block. -/
def fTS : Cut2 := cutG 2826 [(.r14, .var 48), (.r15, .var 53), (.rbx, .var 54)] []

/-- `.LBB1172_271`: RAX the padding's last element (region 10, 24 bytes, base ghost 55). -/
def fTL : Cut2 := cutG 2828 [(.rax, .ptr 10 0), (.r14, .var 48), (.r15, .var 53)] [] [(55, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
