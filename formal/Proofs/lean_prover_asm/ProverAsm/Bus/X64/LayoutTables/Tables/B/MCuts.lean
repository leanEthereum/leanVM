module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the cuts of the message cells' loop

After `bytecode` the code copies the cells' lanes in the odd layout (`.LCPI1172_6` to `.LCPI1172_13`,
`.LCPI1172_18` to `.LCPI1172_21`) to the frame's 408 and in the even layout (`.LCPI1172_6` to `.LCPI1172_17`) to
1416: each cell's two limbs' `Option<usize>` (tag, lane) pairs (`laneW`). Then the loop at 716 reads the thirteen
message and capacity cells, `msgStep`; at its head `mH c`, cell `c` next (R13 `c`, R14 `8 + 32c`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cells' lanes on the frame: the odd layout's pairs from 408 (the first `None`), the even layout's from 1416
(the 17th `None`). -/
def laneW : List Write :=
  [⟨0, 408, 8, .lit 0⟩] ++
    (List.range 25).flatMap (fun i => [⟨0, 424 + 16 * i, 8, .lit 1⟩, ⟨0, 432 + 16 * i, 8, .lit i⟩]) ++
    (List.range 17).flatMap (fun i => [⟨0, 1416 + 16 * i, 8, .lit 1⟩, ⟨0, 1424 + 16 * i, 8, .lit i⟩]) ++
    [⟨0, 1688, 8, .lit 0⟩] ++
    (List.range 8).flatMap fun i => [⟨0, 1704 + 16 * i, 8, .lit 1⟩, ⟨0, 1712 + 16 * i, 8, .lit (17 + i)⟩]

/-- The words of the message cells' loop: `bWS`, `fp` and `pc` at 344 and 352, the lanes. -/
def mW : List Write := bWS ++ [⟨0, 344, 8, .var 32⟩, ⟨0, 352, 8, .var 31⟩] ++ laneW

/-- The loop's registers at cell `c`: the columns' length (RBX), the values' `Vec` at 88 (RBP), the second limb's
form at 280 (R12), `c` (R13), `8 + 32c` (R14), the closure at 1032 (R15). -/
def mR (c : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit lenB), (.rbp, .ptr 0 88), (.r12, .ptr 0 280), (.r13, .lit c), (.r14, .lit (8 + 32 * c)),
    (.r15, .ptr 0 1032)]

/-- The message cells' loop head, cell `c` next; the first `limb` returns to 737. -/
def mH (c : Nat) : Cut2 := cutB 716 (mR c) mW (ret := 737)

/-- The cuts' directives from `bBC` on. -/
def cutsBM : List Nat := cutsBO ++ [664, 716]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
