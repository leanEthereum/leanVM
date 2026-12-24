module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsS
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsS

/-!
# `tables`' phase F: the cuts from the stores to `state_derived`

After `store[2]`'s last `add` (`s2A3`) the leaf moves the three stores to the frame's 88, 112 and 136 (the
`[Form; 3]` `memory` reads), writes `Flushes::default()` at 408 and calls `col(pc, 1)` into 280 (`fC1`); then
`col(fp, 0)` is built inline at 200 (`fM9` to `fB10`, a record at `fSD`) and `state_derived` gives the `Flushes` its
first row (`fS`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives from `store[2]`'s last `add` to `state_derived`. -/
def cutsT : List Nat := [2521, 2543, 2545, 2547, 2551, 2553, 2564, 2570]

/-- After `col(pc, 1)`: its form at the frame's 280; `malloc(8)` returns to 2545. -/
def fC1 : Cut2 := cutG 2543 [] fW1 (ret := 2545)

/-- After `malloc(8)` for `col(fp, 0)`'s key, its result RAX (ghost 48); `handle_alloc_error` returns to 4000. -/
def fM9 : Cut2 := cutG 2545 [(.rax, .var 48)] fW1 (ret := 4000)

/-- The key's buffer (region 10); `malloc` returns to 2551. -/
def fB9 : Cut2 := cutG 2547 [(.rax, .ptr 10 0)] fW1 [(48, 8)] (ret := 2551)

/-- After `malloc(544)`, its result RAX (ghost 49), the key `[fp]` (`[1]`) in its buffer (RBX); `handle_alloc_error`
returns to 4005. -/
def fM10 : Cut2 := cutG 2551 [(.rbx, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyW 10 [.lit 1]) [(48, 8)] (ret := 4005)

/-- The leaf (region 11). -/
def fB10 : Cut2 :=
  cutG 2553 [(.rbx, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyW 10 [.lit 1]) [(48, 8), (49, 544)]

/-- `col(fp, 0)` a record at the frame's 200; `state_derived` returns to 2570. -/
def fSD : Cut2 := cutG 2564 [] fW1 (ret := 2570)

/-- After `state_derived`: the `Flushes` at the frame's 408 its first row; `malloc(120)` returns to 2573. -/
def fS : Cut2 := cutG 2570 [] fW1 (ret := 2573)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
