module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab

/-!
# `tables`' phase E: the cuts of SET's `Table`

From `eMC` (SET's `Flushes` done) the code copies the `Flushes` to the frame's 440, loads the column count (the
frame's 72, the columns' length) and calls `malloc(24 · len)` for the padding (`eTM`); past the null test (`eTB`)
`memset` zeroes all but the last element (`eTS`), the last element (`.LBB1172_199`, `eTL`) is zeroed by the leaf
that writes the `Table` at the frame's 920 and reaches F's entry `fE`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives of SET's `Table`. -/
def cutsET : List Nat := [1908, 1924, 1927, 1934, 1936, 1958]

/-- After `malloc(24 · len)`: RAX the block (ghost 48), R15 the column count, RBX the padding's bytes;
`handle_error` returns to 4277. -/
def eTM : Cut2 := cutG 1924 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 4277)

/-- The block nonzero; `memset` returns to 1934. -/
def eTB : Cut2 := cutG 1927 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 1934)

/-- After `memset` of the padding's first `len - 1` elements: R14 the block. -/
def eTS : Cut2 := cutG 1934 [(.r14, .var 48), (.r15, .var 53), (.rbx, .var 54)] []

/-- `.LBB1172_199`: RAX the padding's last element (region 10, 24 bytes, base ghost 55). -/
def eTL : Cut2 := cutG 1936 [(.rax, .ptr 10 0), (.r14, .var 48), (.r15, .var 53)] [] [(55, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
