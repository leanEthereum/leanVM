module

public import Elf.X64.Sym
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1

/-!
# The `lanes` closure of `witness::run`'s `block`: the template at its word loop's head

`block`'s closure `lanes` (`witness.rs:241`), with `run`'s `commit` (`Column::write`) inlined, is the
ingested `ProverX64V3Clmul.KeccakGkr.Closure1Closure1`. For each lane and each word `w < 8` of the
block it gathers the 64 rows `state[64·lane + z][w]`, transposes them (`witness::avx2::transpose64`:
`transpose4`, the swaps for `j = 8, 4, 2, 1` as loops over the 16 spilled registers, the `vpshufb`
fix, `transpose4` back) and copies the 64 words into the column.

`gatherS` is the executor's state at the word loop's head (directive `gatherAt`, `.LClosure1Closure1_3`),
from which the walk runs the whole transpose, its loops of constant trip count unrolled, to the
commit (`commitAt`):
- region 0 the frame from the aligned RSP (1248 bytes, 32-aligned), with the closure's spilled
  arguments and counters (the state's address at offset 64, ghost 27);
- region 1 the state's 64 rows of this lane and word: `state + 4096·lane + 8·w`, the address the code
  forms from R14 (ghost 19, `4096·lane`), the state's address and RAX (ghost 18, `w`); each row a
  word at offset `64 z`;
- regions 2 to 5 the constants the code reads RIP-relative: the `vpshufb` mask `.LCPI214_4` and the
  swap masks `.LCPI214_1` to `.LCPI214_3`;
- YMM9 the 16-bit mask `0x00ff` of the swap for `j = 8`.

The stage cuts (`stageAt`) split the walk where the transpose's expressions would otherwise grow
past what a bit-level check (`ProverAsm.Witness.X64.BitNF`) evaluates: each swap loop's head and the
commit.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The word loop's head, `.LClosure1Closure1_3`. -/
def gatherAt : Nat := 54

/-- The heads of the swap loops for `j = 8, 4, 2, 1` (`.LClosure1Closure1_4`, `_6`, `_8`, `_10`). -/
def stageAt : List Nat := [257, 286, 328, 359]

/-- The commit: the transposed rows at frame offset 96, the column's address loaded next. -/
def commitAt : Nat := 508

/-- The `vpshufb` mask `.LCPI214_4`, as four little-endian words. -/
def shufMask : List Nat :=
  [0x0908010009080100, 0x0b0a03020b0a0302, 0x1d1c15141d1c1514, 0x1f1e17161f1e1716]

/-- The swap masks `.LCPI214_1` to `.LCPI214_3` (`j = 4, 2, 1`). -/
def swapMasks : List Nat := [1085102592571150095, 3689348814741910323, 6148914691236517205]

/-- The swap mask for `j = 8`, YMM9's four lanes (`vpbroadcastw .LCPI214_5`). -/
def mask8 : Nat := 0x00ff00ff00ff00ff

/-- The address of the rows: R14 plus the state's address plus `8 w`. -/
def rowsAddr : Sym := .bin .add .W64 (.var 19) (.bin .add .W64 (.var 27) (.bin .mul .W64 (.var 18) (.lit 8)))

/-- **The state at the word loop's head.** -/
def gatherS : SState :=
  ((init [1248, 4040, 32, 8, 8, 8]
      [(.rsp, .ptr 0 0), (.rax, .var 18), (.r14, .var 19), (.r13, .ptr 0 96)]
      (labels := [(".LCPI214_4", 2), (".LCPI214_1", 3), (".LCPI214_2", 4), (".LCPI214_3", 5)])
      (aliases := [(rowsAddr, 1, 0)])).withKnownBytes 0 64 8 (.var 27)
    |>.withBound (alignFact 0 16).1 (alignFact 0 16).2 |>.withBound (alignFact 0 32).1 (alignFact 0 32).2
    |>.withBound (alignFact 2 32).1 (alignFact 2 32).2
    |>.withKnownBytes 0 48 8 (.var 20) |>.withKnownBytes 0 56 8 (.var 21)
    |>.withKnownBytes 0 24 8 (.var 22) |>.withKnownBytes 0 16 8 (.var 23)
    |>.withKnownBytes 0 8 8 (.var 24) |>.withKnownBytes 0 32 8 (.var 25)
    |>.withKnownBytes 0 72 8 (.var 26)
    |>.withKnownBytes 2 0 8 (.lit (shufMask.getD 0 0)) |>.withKnownBytes 2 8 8 (.lit (shufMask.getD 1 0))
    |>.withKnownBytes 2 16 8 (.lit (shufMask.getD 2 0)) |>.withKnownBytes 2 24 8 (.lit (shufMask.getD 3 0))
    |>.withKnownBytes 3 0 8 (.lit (swapMasks.getD 0 0)) |>.withKnownBytes 4 0 8 (.lit (swapMasks.getD 1 0))
    |>.withKnownBytes 5 0 8 (.lit (swapMasks.getD 2 0)))
  |> fun S => { S with
    vregs := [(.mm9, [.lit mask8, .lit mask8, .lit mask8, .lit mask8])]
    roRegions := [1, 2, 3, 4, 5] }

end

end ProverAsm.Witness.X64.Lanes
