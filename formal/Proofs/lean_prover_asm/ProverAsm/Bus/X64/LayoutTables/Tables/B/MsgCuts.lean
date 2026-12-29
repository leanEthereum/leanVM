module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Res
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Res

/-!
# `tables`' phase B: the cuts of a message cell's body

Cell `c`'s body, from the loop's head `mH c`: `limb(e, o, false)` into the frame's 24 (`mL1 c`, its height word at
32 the ghost 130), `limb(e, o, true)` into 280 (`mL2 c`, the ghost 131 at 288), `malloc(544)` (`mM c`, `mB c`),
`constant(0)` inline at 136 and the limbs moved to 88 and 112 (`mK c`), `prod(fp, col, e)` into 280 (`mP c`),
`memory` (`mD c`), `drop_glue` of the three values (`mX c`), and back to the head.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The closure `limb` at the frame's 1032: its captures' pointers, to the cell at 56, `val` at 1280, `in_odd` at
1392 and `fill` at 1384; the cell `c` at 56. -/
def limbClW (c : Nat) : List Write :=
  [⟨0, 56, 8, .lit c⟩, ⟨0, 1032, 8, .ptr 0 407⟩, ⟨0, 1040, 8, .ptr 0 56⟩, ⟨0, 1048, 8, .ptr 0 1280⟩,
    ⟨0, 1056, 8, .ptr 0 1392⟩, ⟨0, 1064, 8, .ptr 0 1384⟩]

/-- After the first `limb`, its height word at the frame's 32 (ghost 130); the second returns to 747. -/
def mL1 (c : Nat) : Cut2 := cutB 737 (mR c) (mW ++ limbClW c ++ [⟨0, 32, 8, .var 130⟩]) (ret := 747)

/-- The words after the second `limb`: its height word at 288 (ghost 131). -/
def mWL (c : Nat) : List Write := mW ++ limbClW c ++ [⟨0, 32, 8, .var 130⟩, ⟨0, 288, 8, .var 131⟩]

/-- After the second `limb`; `malloc(544)` returns to 749. -/
def mL2 (c : Nat) : Cut2 := cutB 747 (mR c) (mWL c) (ret := 749)

/-- After `malloc(544)`, its result RAX (ghost 132); `handle_alloc_error` returns to 3687. -/
def mM (c : Nat) : Cut2 := cutB 749 (mR c ++ [(.rax, .var 132)]) (mWL c) (ret := 3687)

/-- The constant's leaf (region 50). -/
def mB (c : Nat) : Cut2 := cutB 751 (mR c ++ [(.rax, .ptr 50 0)]) (mWL c) [(132, 544)]

/-- The words once the values are at the frame's 88: the cell, the three height words. -/
def mWK (c : Nat) : List Write :=
  mW ++ [⟨0, 56, 8, .lit c⟩, ⟨0, 96, 8, .var 130⟩, ⟨0, 120, 8, .var 131⟩, ⟨0, 144, 8, .lit 0⟩]

/-- The values at the frame's 88, 112 and 136; `prod` returns to 795. -/
def mK (c : Nat) : Cut2 := cutB 769 (mR c) (mWK c) (ret := 795)

/-- The address at the frame's 280; `memory` returns to 801. -/
def mP (c : Nat) : Cut2 := cutB 795 (mR c) (mWK c) (ret := 801)

/-- After `memory`; `drop_glue` returns to 804. -/
def mD (c : Nat) : Cut2 := cutB 801 (mR c) mW (ret := 804)

/-- After `drop_glue`. -/
def mX (c : Nat) : Cut2 := cutB 804 (mR c) mW

/-- The words of the value slot cells' loop: `mW` but the frame's 328, 336, 352 and 360, which the loop reuses. -/
def slotWB : List Write := mW.filter fun w => !([328, 336, 352, 360].contains w.off)

/-- The value slot cells' loop head, slot `k` next: RCX `16k`, R15 `k`; the first `value_column` returns to 830. -/
def slotH (k : Nat) : Cut2 := cutB 811 [(.rbx, .lit lenB), (.rcx, .lit (16 * k)), (.r15, .lit k)] slotWB (ret := 830)

/-- The cuts' directives of the message cells' loop. -/
def cutsBK : List Nat := cutsBV ++ [737, 747, 749, 751, 769, 795, 801, 804, 811]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
