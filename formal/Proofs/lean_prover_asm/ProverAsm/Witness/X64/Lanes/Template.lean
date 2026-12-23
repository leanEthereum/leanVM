module

public import Elf.X64.Sym
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1

/-!
# The `lanes` closure of `witness::run`'s `block`: the cuts of its transpose

`block`'s closure `lanes` (`witness.rs:241`), with `run`'s `commit` (`Column::write`) inlined, is the
ingested `ProverX64V3Clmul.KeccakGkr.Closure1Closure1`. For each lane and each word `w < 8` of the
block it gathers the 64 rows `state[64·lane + z][w]`, transposes them (`witness::avx2::transpose64`:
`transpose4`, the swaps for `j = 8, 4, 2, 1` as loops over the 16 spilled registers, the `vpshufb`
fix, `transpose4` back) and copies the 64 words into the column.

The transpose is walked in stages from the word loop's head (`gatherAt`, `.LClosure1Closure1_3`) to
the commit (`commitAt`), on templates over the closure's setting (`ProverAsm.Witness.X64.Lanes.Stage`).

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

/-- The swap mask for `j = 8`, YMM9's four lanes (`vpbroadcastw .LCPI214_5`). -/
def mask8 : Nat := 0x00ff00ff00ff00ff

/-- The address of the rows: R14 plus the state's address plus `8 w`. -/
def rowsAddr : Sym := .bin .add .W64 (.var 19) (.bin .add .W64 (.var 27) (.bin .mul .W64 (.var 18) (.lit 8)))

end

end ProverAsm.Witness.X64.Lanes
