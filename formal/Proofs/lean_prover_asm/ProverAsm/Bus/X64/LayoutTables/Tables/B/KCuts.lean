module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts

/-!
# `tables`' phase B: the cuts of an output cell's body and of B's end

Output cell `c`'s body, from the loop's head `kH c` (`three`'s block region 50 throughout): `layout_limb` into the
frame's 848 (`kL1 c`) and 824 (`kL2 c`), `prod(fp, o_out, c)` into 24 (`kP c`), `placed(base, 2c)` into 56 (`kQ1 c`,
its height word at 64 the ghost 130) and `placed(base, 2c + 1)` into 1032 (`kQ2 c`, the ghost 131 at 1040); the
first result moves to 280 (`kV c`, before the cell's branch: cells 3 to 12 then write their flag over 56),
`malloc(544)` (`kM c`, ghost 132; `kB c`, region 51), `constant(0)` inline at 136 and
the results moved to 88 and 112 (`kK c`), `memory` (cells 0 and 1) or `memory_if_any` (`kD c` after it), the values
dropped (`kX c`), and back to the head. For cells 3 to 12 the walk to `malloc` writes the flag `state` (82) at the
frame's 56; cell 2's flags are `three`'s.

B's end: from `kX 12` the walk moves KECCAK's `Flushes` from the frame's 1176 to 88 and drops `three`'s region
(`kE`, its base the ghost 120), `free` takes `three` back (`kF`), then `bEnd`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- B's records in the output loop with the address at the frame's 24 of height `0`, from `prod` to the row. -/
abbrev rBKz (n : Nat) : GRecs := { rBK n with hz := [24] }

/-- The output loop's words: `kWB`, `three`. -/
abbrev kWBV : List Write := kWB ++ kWV

/-- `three`'s block being filled: ghost 120, 32 bytes. -/
abbrev kBl : List (Nat × Nat) := [(120, 32)]

/-- `malloc(544)`'s return for cell `c`: its body's three branches (cells 0 and 1, 2, and 3 to 12). -/
def kMi (c : Nat) : Nat := if c < 2 then 1163 else if c = 2 then 1197 else 1234

/-- `handle_alloc_error`'s return after `malloc(544)` for cell `c`. -/
def kMh (c : Nat) : Nat := if c < 2 then 3758 else if c = 2 then 3768 else 3763

/-- The values' cut for cell `c`: after `constant(0)` and the moves. -/
def kKi (c : Nat) : Nat := if c < 2 then 1184 else if c = 2 then 1217 else 1255

/-- `memory`'s or `memory_if_any`'s return for cell `c`. -/
def kDi (c : Nat) : Nat := if c < 2 then 1189 else if c = 2 then 1225 else 1262

/-- `drop_glue`'s return for cell `c`. -/
def kXi (c : Nat) : Nat := if c < 2 then 1192 else if c = 2 then 1228 else 1265

/-- The flag `state` at the frame's 56, for cells 3 to 12. -/
def kFl (c : Nat) : List Write := if 3 ≤ c then [⟨0, 56, 8, .lit 82⟩] else []

/-- The count register at `kK c`: RDX (cells 0 and 1) or R8 (cells 3 to 12) `123 + c`. -/
def kKr (c : Nat) : List (Reg64 × Sym) :=
  if c < 2 then [(.rdx, .lit (123 + c))] else if c = 2 then [] else [(.r8, .lit (123 + c))]

/-- After the first `layout_limb`; the second returns to 1130. -/
def kL1 (c : Nat) : Cut2 := cutB 1106 (kR c) kWBV kBl (ret := 1130)

/-- After the second `layout_limb`; `prod` returns to 1135. -/
def kL2 (c : Nat) : Cut2 := cutB 1130 (kR c) kWBV kBl (ret := 1135)

/-- After `prod`; the first `placed` returns to 1145. -/
def kP (c : Nat) : Cut2 := cutB 1135 (kR c) kWBV kBl (ret := 1145)

/-- After the first `placed`, its height word (ghost 130); the second returns to 1155. -/
def kQ1 (c : Nat) : Cut2 := cutB 1145 (kR c) (kWBV ++ [⟨0, 64, 8, .var 130⟩]) kBl (ret := 1155)

/-- After the second `placed`, its height word (ghost 131). -/
def kQ2 (c : Nat) : Cut2 := cutB 1155 (kR c) (kWBV ++ [⟨0, 64, 8, .var 130⟩, ⟨0, 1040, 8, .var 131⟩]) kBl

/-- The first result moved to the frame's 280, before the cell's branch (directive 1159); `malloc(544)` returns to
`kMi c`. -/
def kV (c : Nat) : Cut2 := cutB 1159 (kR c) (kWBV ++ [⟨0, 288, 8, .var 130⟩, ⟨0, 1040, 8, .var 131⟩]) kBl (ret := kMi c)

/-- The words from the first result's move to 280 until the values' cut. -/
def kWM (c : Nat) : List Write := kWBV ++ [⟨0, 288, 8, .var 130⟩, ⟨0, 1040, 8, .var 131⟩] ++ kFl c

/-- After `malloc(544)`, its result RAX (ghost 132). -/
def kM (c : Nat) : Cut2 := cutB (kMi c) (kR c ++ [(.rax, .var 132)]) (kWM c) kBl (ret := kMh c)

/-- The constant's leaf (region 51). -/
def kB (c : Nat) : Cut2 := cutB (kMi c + 2) (kR c ++ [(.rax, .ptr 51 0)]) (kWM c) (kBl ++ [(132, 544)])

/-- The values at the frame's 88, 112 and 136, their height words; the row's call returns to `kDi c`. -/
def kK (c : Nat) : Cut2 :=
  cutB (kKi c) (kR c ++ kKr c)
    (kWBV ++ [⟨0, 96, 8, .var 130⟩, ⟨0, 120, 8, .var 131⟩, ⟨0, 144, 8, .lit 0⟩] ++ kFl c) kBl (ret := kDi c)

/-- After the row's call; `drop_glue` returns to `kXi c`. -/
def kD (c : Nat) : Cut2 := cutB (kDi c) (kR c) kWBV kBl (ret := kXi c)

/-- After `drop_glue`. -/
def kX (c : Nat) : Cut2 := cutB (kXi c) (kR c) kWBV kBl

/-- B's end before `free`: the `Flushes` at the frame's 88, `three`'s pointer (the ghost 120) at 48 and its
capacity at 328; `free` returns to 1276. -/
def kE : Cut2 := cutB 1271 [(.rbx, .lit lenB)] [⟨0, 48, 8, .var 120⟩, ⟨0, 328, 8, .lit 4⟩] (ret := 1276)

/-- After `free`. -/
def kF : Cut2 := cutB 1276 [(.rbx, .lit lenB)] []

/-- The cuts' directives of the output loop and B's end. -/
def cutsBOut : List Nat :=
  cutsBV ++ [1106, 1130, 1135, 1145, 1155, 1159, 1163, 1165, 1184, 1189, 1192, 1197, 1199, 1217, 1225, 1228, 1234,
    1236, 1255, 1262, 1265, 1271, 1276, 1277]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
