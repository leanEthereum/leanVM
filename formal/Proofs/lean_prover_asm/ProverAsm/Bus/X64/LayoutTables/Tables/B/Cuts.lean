module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Labels
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Labels
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts

/-!
# `tables`' phase B: the cuts

Phase B (directives 258 to 1277) is `flushes_keccak`, inlined. Its entry has `keccak_columns`' `Vec<String>` at
the frame's 1176 (its capacity and pointer the ghosts 54 and 55, its length `lenB`); the code copies the capacity
to the frame's 384, the pointer to 376 and the length to RBX, then calls three `cols(KECCAK_HEAD, [..])` of four
names each (`pc`, `fp`, `F`, `fill` into the frame's 1416; `o_m0` to `o_m3` into 200; `o_tail`, `o_b8`, `o_cap`,
`o_out` into 1416 again) and runs the inlined `cols(KECCAK_HEAD, ["o_x0", "o_x1"])`, two loops comparing
`KECCAK_HEAD`'s names with `"o_x0"` and `"o_x1"`, which the walk unrolls over the label regions' words (`labWB`).

Offsets are the frame region's (RSP is 8 into it): the code's `N(%rsp)` is the frame's `N + 8`.

Every cut of B is G's before the result's buffer (`buf := false`) with B's label regions (`labsB`, regions 10 to
49) and their words; the blocks the code fills are regions from 50 on.

Ghosts: those of G's cuts below 31; 31 to 42 the three `cols`' columns (`clB`'s first twelve); 54 and 55 the
columns' capacity and pointer; from 60 the label regions.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- `keccak_columns`' length, which phase B keeps in RBX. -/
abbrev lenB : Nat := keccakColumnsRs.length

/-- A cut of phase B at `i`: G's before the result's buffer, with B's label regions and their words. -/
def cutB (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  cutG i regs (labWB ++ words) blks ret (buf := false) (labs := labsB)

/-- Phase B's cut directives: each call's return. -/
def cutsB : List Nat := [258, 280, 302, 320, 419]

/-- The columns' header at the frame's 1176: capacity (ghost 54), pointer (ghost 55), length `lenB`. -/
def hdrW : List Write := [⟨0, 1176, 8, .var 54⟩, ⟨0, 1184, 8, .var 55⟩, ⟨0, 1192, 8, .lit lenB⟩]

/-- `aEnd`: phase A done, KECCAK's columns at the frame's 1176; the first `cols` returns to 280. -/
def bA : Cut2 := cutB 258 [] hdrW (ret := 280)

/-- The columns' header, its capacity and pointer copied to the frame's 384 and 376. -/
def capW : List Write := hdrW ++ [⟨0, 384, 8, .var 54⟩, ⟨0, 376, 8, .var 55⟩]

/-- After the first `cols`: `pc`, `fp`, `F`, `fill` at the frame's 1416 (ghosts 31 to 34), the length in RBX; the
second `cols` returns to 302. -/
def bC1 : Cut2 := cutB 280 [(.rbx, .lit lenB)] (capW ++ colsW 1416 4 31) (ret := 302)

/-- The registers from the second `cols` on: the length (RBX), `pc` (R13), `fp` (R14), `F` (R12). -/
def bR1 : List (Reg64 × Sym) := [(.rbx, .lit lenB), (.r13, .var 31), (.r14, .var 32), (.r12, .var 33)]

/-- The words from the second `cols` on: `capW`, `fill` at the frame's 1384. -/
def bW1 : List Write := capW ++ [⟨0, 1384, 8, .var 34⟩]

/-- After the second `cols`: `o_m0` to `o_m3` at the frame's 200 (ghosts 35 to 38); the third `cols` returns to
320. -/
def bC2 : Cut2 := cutB 302 bR1 (bW1 ++ colsW 200 4 35) (ret := 320)

/-- After the third `cols`: `o_tail`, `o_b8`, `o_cap`, `o_out` at the frame's 1416 (ghosts 39 to 42), `KECCAK_HEAD`
in R15; `col(pc, 1)` returns to 419. -/
def bC3 : Cut2 := cutB 320 (bR1 ++ [(.r15, .label keccakHeadLabel)]) (bW1 ++ colsW 200 4 35 ++ colsW 1416 4 39)
  (ret := 419)

/-- `bEnd`: phase B done, KECCAK's `Flushes` at the frame's 88, the columns' capacity at 384 and pointer at 376,
their length in RBX; `free` (the cells' `Vec`) returns to 1294 at phase C's `malloc`. -/
def bEnd : Cut2 := cutB 1277 [(.rbx, .lit lenB)] [] (ret := 1294)

/-- The 32-byte tables `.LCPI1172_3` to `.LCPI1172_21` (regions 29 to 47) 32-aligned, as `vmovaps` reads them. -/
def alignB : List (Sym × Nat) := (List.range 19).map fun j => alignFactAt (29 + j) 0 32

/-- A cut of B with `alignB`'s facts besides, for a walk that reads the 32-byte tables. -/
def withAlign (c : Cut2) : Cut2 := { c with bounds := c.bounds ++ alignB }

end

end ProverAsm.Bus.X64.LayoutTables.Tables
