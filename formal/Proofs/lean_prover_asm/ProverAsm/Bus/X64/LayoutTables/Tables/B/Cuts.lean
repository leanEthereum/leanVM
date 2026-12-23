module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Labels
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Labels
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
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
49); the blocks the code fills are regions from 50 on. A cut does not carry the label regions' words: a walk that
reads them starts from the cut with those it reads (`withRo`, a part of `labWB`, and `alignB`'s alignment).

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

/-- A cut of phase B at `i`: G's before the result's buffer, with B's label regions. -/
def cutB (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  cutG i regs words blks ret (buf := false) (labs := labsB)

/-- Phase B's cut directives: each call's return. -/
def cutsB : List Nat := [258, 280, 302, 320, 419, 421, 423, 427, 429, 440, 446]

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

/-- The registers from the third `cols` on: `bR1`, `KECCAK_HEAD` (R15). -/
def bR3 : List (Reg64 × Sym) := bR1 ++ [(.r15, .label keccakHeadLabel)]

/-- The words from `Flushes::default()` on: `fill` at the frame's 1384, `o_m0` to `o_m3` at 200, `o_tail`, `o_b8`,
`o_cap`, `o_out` at 336, 328, 360, 392, `o_x0` and `o_x1` (13, 14) at 1400 and 1408, `79` at 1392, `81` at 1280,
and the `place` columns (`.LCPI1172_3`, `.LCPI1172_4`: 84 to 91) at 920. -/
def bWS : List Write :=
  [⟨0, 1384, 8, .var 34⟩] ++ colsW 200 4 35 ++
    [⟨0, 336, 8, .var 39⟩, ⟨0, 328, 8, .var 40⟩, ⟨0, 360, 8, .var 41⟩, ⟨0, 392, 8, .var 42⟩,
      ⟨0, 1400, 8, .lit 13⟩, ⟨0, 1408, 8, .lit 14⟩, ⟨0, 1392, 8, .lit 79⟩, ⟨0, 1280, 8, .lit 81⟩] ++
    (List.range 8).map fun j => ⟨0, 920 + 8 * j, 8, .lit (84 + j)⟩

/-- After `col(pc, 1)`: its form at the frame's 1416, the `Flushes` at 1176; `malloc(8)` returns to 421. -/
def bC : Cut2 := cutB 419 bR3 bWS (ret := 421)

/-! ## `col(fp, 0)`, inline, and `state_derived`

`col(fp, 0)` built inline: its key's buffer (`malloc(8)`, ghost 48, region 50), its leaf (`malloc(544)`, ghost 49,
region 51), a record at the frame's 408; then `state_derived(pc, fp, col(pc, 1), col(fp, 0))`. -/

/-- After `malloc(8)` for `col(fp, 0)`'s key, its result RAX (ghost 48); `handle_alloc_error` returns to 3808. -/
def bM1 : Cut2 := cutB 421 (bR1 ++ [(.rax, .var 48)]) bWS (ret := 3808)

/-- The key's buffer (region 50); `malloc(544)` returns to 427. -/
def bB1 : Cut2 := cutB 423 (bR1 ++ [(.rax, .ptr 50 0)]) bWS [(48, 8)] (ret := 427)

/-- After `malloc(544)`, the key `[fp]` in its buffer (R15); `handle_alloc_error` returns to 3813. -/
def bM2 : Cut2 := cutB 427 (bR1 ++ [(.r15, .ptr 50 0), (.rax, .var 49)]) (bWS ++ keyW 50 [.var 32]) [(48, 8)]
  (ret := 3813)

/-- The leaf (region 51). -/
def bB2 : Cut2 := cutB 429 (bR1 ++ [(.r15, .ptr 50 0), (.rax, .ptr 51 0)]) (bWS ++ keyW 50 [.var 32])
  [(48, 8), (49, 544)]

/-- `col(fp, 0)` a record at the frame's 408; `state_derived` returns to 446. -/
def bSD : Cut2 := cutB 440 bR1 bWS (ret := 446)

/-- After `state_derived`: the `Flushes` at the frame's 1176 its first row; `malloc(8)` returns to 447. -/
def bS : Cut2 := cutB 446 bR1 bWS (ret := 447)

/-- `bEnd`: phase B done, KECCAK's `Flushes` at the frame's 88, the columns' capacity at 384 and pointer at 376,
their length in RBX; `free` (the cells' `Vec`) returns to 1294 at phase C's `malloc`. -/
def bEnd : Cut2 := cutB 1277 [(.rbx, .lit lenB)] [] (ret := 1294)

/-- The 32-byte tables `.LCPI1172_3` to `.LCPI1172_21` (regions 29 to 47) 32-aligned, as `vmovaps` reads them. -/
def alignB : List (Sym × Nat) := (List.range 19).map fun j => alignFactAt (29 + j) 0 32

/-- A cut of B for a walk that reads read-only data: the label regions' words `ws` (a part of `labWB`) and
`alignB`'s facts besides. -/
def withRo (c : Cut2) (ws : List Write) : Cut2 := { c with words := c.words ++ ws, bounds := c.bounds ++ alignB }

end

end ProverAsm.Bus.X64.LayoutTables.Tables
