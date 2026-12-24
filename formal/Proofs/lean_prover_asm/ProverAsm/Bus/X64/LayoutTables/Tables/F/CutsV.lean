module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU

/-!
# `tables`' phase F: the cuts of `memory` and the second `memory_cols`

From `fMC1` (2736): `memory(prod(3, 7, 0), cnt_target, &store)`, its address built inline (the key `[3, 7]` in region
10, the leaf region 11) and a record at the frame's 200 (`fD15`, its height word `0` known); then
`memory_cols(prod(1, 4, 0), cnt_local, &v3)` likewise (`fD17`), the columns `v3` at the frame's 824. After it
(`fMC2`), a leaf moves the `Flushes` from the frame's 408 to 200 and `drop_glue::<[Form]>` drops the three stores
(`fDr`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives of `memory`, the second `memory_cols` and the stores' drop. -/
def cutsV : List Nat := [2736, 2739, 2741, 2746, 2748, 2759, 2764, 2767, 2769, 2774, 2776, 2787, 2793, 2801]

/-! ## `memory` -/

/-- After `malloc(16)` for `prod(3, 7, 0)`'s key; `handle_alloc_error` returns to 3784. -/
def fM14 : Cut2 := cutG 2739 [(.rax, .var 48)] fW1 (ret := 3784)

/-- The key's buffer (region 10); `malloc(544)` returns to 2746. -/
def fB14 : Cut2 := cutG 2741 [(.rax, .ptr 10 0)] fW1 [(48, 16)] (ret := 2746)

/-- After `malloc(544)`, the key `[3, 7]` in its buffer (R15); `handle_alloc_error` returns to 4065. -/
def fM15 : Cut2 := cutG 2746 [(.r15, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyW 10 [.lit 3, .lit 7]) [(48, 16)]
  (ret := 4065)

/-- The leaf (region 11). -/
def fB15 : Cut2 := cutG 2748 [(.r15, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyW 10 [.lit 3, .lit 7])
  [(48, 16), (49, 544)]

/-- `prod(3, 7, 0)` a record at the frame's 200, its height word `0`; `memory` returns to 2764. -/
def fD15 : Cut2 := cutG 2759 [] (fW1 ++ [⟨0, 208, 8, .lit 0⟩]) (ret := 2764)

/-- After `memory`; `malloc(16)` returns to 2767. -/
def fMM : Cut2 := cutG 2764 [] fW1 (ret := 2767)

/-! ## The second `memory_cols` -/

/-- After `malloc(16)` for `prod(1, 4, 0)`'s key; `handle_alloc_error` returns to 3784. -/
def fM16 : Cut2 := cutG 2767 [(.rax, .var 48)] fW1 (ret := 3784)

/-- The key's buffer (region 10); `malloc(544)` returns to 2774. -/
def fB16 : Cut2 := cutG 2769 [(.rax, .ptr 10 0)] fW1 [(48, 16)] (ret := 2774)

/-- After `malloc(544)`, the key `[1, 4]` in its buffer (R15); `handle_alloc_error` returns to 4070. -/
def fM17 : Cut2 := cutG 2774 [(.r15, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyW 10 [.lit 1, .lit 4]) [(48, 16)]
  (ret := 4070)

/-- The leaf (region 11). -/
def fB17 : Cut2 := cutG 2776 [(.r15, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyW 10 [.lit 1, .lit 4])
  [(48, 16), (49, 544)]

/-- `prod(1, 4, 0)` a record at the frame's 200, its height word `0`; `memory_cols` returns to 2793. -/
def fD17 : Cut2 := cutG 2787 [] (fW1 ++ [⟨0, 208, 8, .lit 0⟩]) (ret := 2793)

/-- After the second `memory_cols`: DEREF's `Flushes` done, the columns `v3` no longer known (`memory_cols` may write
its slice); `drop_glue::<[Form]>` returns to 2801. -/
def fMC2 : Cut2 := cutG 2793 [] kept4W (ret := 2801)

/-- After the stores' drop, the `Flushes` at the frame's 200; `malloc` returns to 2817. -/
def fDr : Cut2 := cutG 2801 [] kept4W (ret := 2817)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
