module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab

/-!
# `tables`' phase D: the cuts

Phase D (directives 1542 to 1658) allocates the result's buffer (`malloc(624)`, its address on the frame's 392),
then builds XOR's and MUL's `Table`s: for each, `named(ARITH_COLUMNS)` into the frame's 920 and
`flushes_arith(opcode, multiply)` into the frame's 88, then the `Table` from them as in E (`g_tabMal` to `g_table`):
XOR's at the frame's 1176, MUL's at 1032. Its cuts are G's (`cutG`), without the result's buffer (`buf := false`)
until `arR`; `arB` has the new block as region 10 (ghost 48), and the edge from `arB` to `arR` makes it region 6
(ghost 22).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- Phase D's cut directives: each call's return, each `malloc`'s null test's other side, the result's buffer as
region 6, each padding's last element, and E's entry. -/
def cutsD : List Nat :=
  [1542, 1544, 1545, 1547, 1548, 1551, 1555, 1571, 1573, 1580, 1582, 1602, 1607, 1611, 1628, 1630, 1637, 1639, 1659]

/-- `cEnd`: phase C done (KECCAK's `Table` at the frame's 1832), no result's buffer yet; `malloc(624)` returns to
1544. -/
def arC : Cut2 := cutG 1542 [] [] (ret := 1544) (buf := false)

/-- After `malloc(624)`, its result RAX (ghost 48). -/
def arM : Cut2 := cutG 1544 [(.rax, .var 48)] [] (buf := false)

/-- The result stored at the frame's 392; `handle_alloc_error` returns to 3835. -/
def arM1 : Cut2 := cutG 1545 [(.rax, .var 48)] [⟨0, 392, 8, .var 48⟩] (ret := 3835) (buf := false)

/-- The block nonzero, region 10, its address on the frame's 392. -/
def arB : Cut2 := cutG 1547 [] [⟨0, 392, 8, .ptr 10 0⟩] [(48, 624)] (buf := false)

/-- The result's buffer region 6 (ghost 22); RSI `ARITH_COLUMNS`; `named` returns to 1551. -/
def arR : Cut2 := cutG 1548 [(.rsi, .label arithColumnsLabel)] [] (ret := 1551)

/-! ## XOR's `Table` -/

/-- After `named(ARITH_COLUMNS)`: the columns at the frame's 920; `flushes_arith(XOR, false)` returns to 1555. -/
def arN : Cut2 := cutG 1551 [] [] (ret := 1555)

/-- After `flushes_arith`: XOR's `Flushes` at the frame's 88; `malloc(24 · len)` returns to 1571. -/
def arF : Cut2 := cutG 1555 [] [] (ret := 1571)

/-- After `malloc(24 · len)`: RAX the block (ghost 48), R15 the column count, RBX the padding's bytes;
`handle_error` returns to 4266. -/
def arTM : Cut2 := cutG 1571 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 4266)

/-- The block nonzero; `memset` returns to 1580. -/
def arTB : Cut2 := cutG 1573 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 1580)

/-- After `memset` of the padding's first `len - 1` elements: R14 the block. -/
def arTS : Cut2 := cutG 1580 [(.r14, .var 48), (.r15, .var 53), (.rbx, .var 54)] []

/-- `.LBB1172_164`: RAX the padding's last element (region 10, 24 bytes, base ghost 55). -/
def arTL : Cut2 := cutG 1582 [(.rax, .ptr 10 0), (.r14, .var 48), (.r15, .var 53)] [] [(55, 24)]

/-! ## MUL's `Table` -/

/-- XOR's `Table` at the frame's 1176; `named(ARITH_COLUMNS)` returns to 1607. -/
def arX : Cut2 := cutG 1602 [] [] (ret := 1607)

/-- After `named`: the columns at the frame's 920; `flushes_arith(MUL, true)` returns to 1611. -/
def arN2 : Cut2 := cutG 1607 [] [] (ret := 1611)

/-- After `flushes_arith`: MUL's `Flushes` at the frame's 88; `malloc(24 · len)` returns to 1628. -/
def arF2 : Cut2 := cutG 1611 [] [] (ret := 1628)

/-- After `malloc(24 · len)`; `handle_error` returns to 4272. -/
def arTM2 : Cut2 := cutG 1628 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 4272)

/-- The block nonzero; `memset` returns to 1637. -/
def arTB2 : Cut2 := cutG 1630 [(.rax, .var 48), (.r15, .var 53), (.rbx, .var 54)] [] (ret := 1637)

/-- After `memset`. -/
def arTS2 : Cut2 := cutG 1637 [(.r14, .var 48), (.r15, .var 53), (.rbx, .var 54)] []

/-- `.LBB1172_172`: the padding's last element. -/
def arTL2 : Cut2 := cutG 1639 [(.rax, .ptr 10 0), (.r14, .var 48), (.r15, .var 53)] [] [(55, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
