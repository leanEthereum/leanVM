module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SD

/-!
# `tables`' phase B: the output cells' flags and the output loop's head

After the value slot cells, the code builds `three`, the flags of `memory_if_any` for output cell 2: `state` (82)
and each `place[c]` whose cells `placedCellsRs (2c)` are 3, in a `Vec` of capacity 4 (`malloc(32)`, ghost 120,
region 50). The loop at 1030 runs over `c < 8`; the only `c` with three cells is 7 (`place[7]`, 91), so the `Vec`
never grows and `do_reserve_and_handle` is not reached. The bounds check `c < 8` before `place[c]` (directive
1047) compares a literal `c ≤ 7` and never branches to `panic_bounds_check`: the walk `wVB` from `vB` has one
leaf, the output loop's head `kH 0`.

The output loop's head `kH c` (directive 1082), cell `c` next: RBP `c`, R12 `12 + 16c`, R14 `2c`, R13 `place` (the
frame's 920), R15 the frame's 88; `three` at the frame's 48 (pointer), 328 (capacity 4) and 336 (length 2).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- B's records in the output loop, its first `n` cells written. -/
abbrev rBK (n : Nat) : GRecs := { rBSt with fl := some (flOut n) }

/-- `place`'s eight columns (`.LCPI1172_3`, `.LCPI1172_4`: 84 to 91) at the frame's 920. -/
def placeW : List Write := (List.range 8).map fun j => ⟨0, 920 + 8 * j, 8, .lit (84 + j)⟩

/-- The words the output loop reads besides `three`: `fp` at 344, `o_out` at 392, `place`, the lanes. -/
def kWB : List Write := [⟨0, 344, 8, .var 32⟩, ⟨0, 392, 8, .var 42⟩] ++ placeW ++ laneW

/-- `three`: its pointer (region 50) at the frame's 48, capacity 4 at 328, length 2 at 336; its flags 82 and 91. -/
def kWV : List Write :=
  [⟨0, 48, 8, .ptr 50 0⟩, ⟨0, 328, 8, .lit 4⟩, ⟨0, 336, 8, .lit 2⟩, ⟨50, 0, 8, .lit 82⟩, ⟨50, 8, 8, .lit 91⟩]

/-- After `malloc(32)` for `three`, its result RAX (ghost 120); `handle_error` returns to 4244. -/
def vM : Cut2 := cutB 1021 [(.rbx, .lit lenB), (.rax, .var 120)] kWB (ret := 4244)

/-- `three`'s buffer (region 50). -/
def vB : Cut2 := cutB 1023 [(.rbx, .lit lenB), (.rax, .ptr 50 0)] kWB [(120, 32)]

/-- The output loop's registers at cell `c`. -/
def kR (c : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit lenB), (.rbp, .lit c), (.r12, .lit (12 + 16 * c)), (.r13, .ptr 0 920), (.r14, .lit (2 * c)),
    (.r15, .ptr 0 88)]

/-- The output loop's head, cell `c` next; the first `layout_limb` returns to 1106. -/
def kH (c : Nat) : Cut2 := cutB 1082 (kR c) (kWB ++ kWV) [(120, 32)] (ret := 1106)

/-- The cuts' directives from `bBC` on, with `three`'s and the output loop's. -/
def cutsBV : List Nat := cutsBM ++ [1021, 1023, 1082]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
