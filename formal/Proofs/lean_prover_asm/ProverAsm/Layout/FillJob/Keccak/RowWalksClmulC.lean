module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[20]` to `r[29]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 20 to 29.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrTq20 := run code jt cuts rTq20.i (withCl rTq20.S)
sym_walk wrRq20 := run code jt cuts rRq20.i (withCl rRq20.S)
sym_walk wrTq21 := run code jt cuts rTq21.i (withCl rTq21.S)
sym_walk wrRq21 := run code jt cuts rRq21.i (withCl rRq21.S)
sym_walk wrTq22 := run code jt cuts rTq22.i (withCl rTq22.S)
sym_walk wrRq22 := run code jt cuts rRq22.i (withCl rRq22.S)
sym_walk wrTq23 := run code jt cuts rTq23.i (withCl rTq23.S)
sym_walk wrRq23 := run code jt cuts rRq23.i (withCl rRq23.S)
sym_walk wrTq24 := run code jt cuts rTq24.i (withCl rTq24.S)
sym_walk wrRq24 := run code jt cuts rRq24.i (withCl rRq24.S)
sym_walk wrTq25 := run code jt cuts rTq25.i (withCl rTq25.S)
sym_walk wrRq25 := run code jt cuts rRq25.i (withCl rRq25.S)
sym_walk wrTq26 := run code jt cuts rTq26.i (withCl rTq26.S)
sym_walk wrRq26 := run code jt cuts rRq26.i (withCl rRq26.S)
sym_walk wrTq27 := run code jt cuts rTq27.i (withCl rTq27.S)
sym_walk wrRq27 := run code jt cuts rRq27.i (withCl rRq27.S)
sym_walk wrTq28 := run code jt cuts rTq28.i (withCl rTq28.S)
sym_walk wrRq28 := run code jt cuts rRq28.i (withCl rRq28.S)
sym_walk wrTq29 := run code jt cuts rTq29.i (withCl rTq29.S)
sym_walk wrRq29 := run code jt cuts rRq29.i (withCl rRq29.S)

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rTq20_rRq20_0 : edgeOk2 (kσ rTq20 rRq20 wrTq20.S0) rTq20 rRq20 (pOf edgeCap rTq20 rRq20) wrTq20.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq20_rGq21_0 : edgeOk2 (kσ rRq20 rGq21 wrRq20.S0) rRq20 rGq21 (pOf edgeCap rRq20 rGq21) wrRq20.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq20_rGq21_3 : edgeOk2 (kσ rRq20 rGq21 wrRq20.S3) rRq20 rGq21 (pOf edgeCap rRq20 rGq21) wrRq20.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq20_rTq21_6 : edgeOk2 (kσ rRq20 rTq21 wrRq20.S6) rRq20 rTq21 (pOf edgeCap rRq20 rTq21) wrRq20.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq21_rRq21_0 : edgeOk2 (kσ rTq21 rRq21 wrTq21.S0) rTq21 rRq21 (pOf edgeCap rTq21 rRq21) wrTq21.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq21_rGq22_0 : edgeOk2 (kσ rRq21 rGq22 wrRq21.S0) rRq21 rGq22 (pOf edgeCap rRq21 rGq22) wrRq21.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq21_rGq22_3 : edgeOk2 (kσ rRq21 rGq22 wrRq21.S3) rRq21 rGq22 (pOf edgeCap rRq21 rGq22) wrRq21.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq21_rTq22_6 : edgeOk2 (kσ rRq21 rTq22 wrRq21.S6) rRq21 rTq22 (pOf edgeCap rRq21 rTq22) wrRq21.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq22_rRq22_0 : edgeOk2 (kσ rTq22 rRq22 wrTq22.S0) rTq22 rRq22 (pOf edgeCap rTq22 rRq22) wrTq22.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq22_rGq23_0 : edgeOk2 (kσ rRq22 rGq23 wrRq22.S0) rRq22 rGq23 (pOf edgeCap rRq22 rGq23) wrRq22.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq22_rGq23_3 : edgeOk2 (kσ rRq22 rGq23 wrRq22.S3) rRq22 rGq23 (pOf edgeCap rRq22 rGq23) wrRq22.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq22_rTq23_6 : edgeOk2 (kσ rRq22 rTq23 wrRq22.S6) rRq22 rTq23 (pOf edgeCap rRq22 rTq23) wrRq22.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq23_rRq23_0 : edgeOk2 (kσ rTq23 rRq23 wrTq23.S0) rTq23 rRq23 (pOf edgeCap rTq23 rRq23) wrTq23.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq23_rGq24_0 : edgeOk2 (kσ rRq23 rGq24 wrRq23.S0) rRq23 rGq24 (pOf edgeCap rRq23 rGq24) wrRq23.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq23_rGq24_3 : edgeOk2 (kσ rRq23 rGq24 wrRq23.S3) rRq23 rGq24 (pOf edgeCap rRq23 rGq24) wrRq23.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq23_rTq24_6 : edgeOk2 (kσ rRq23 rTq24 wrRq23.S6) rRq23 rTq24 (pOf edgeCap rRq23 rTq24) wrRq23.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq24_rRq24_0 : edgeOk2 (kσ rTq24 rRq24 wrTq24.S0) rTq24 rRq24 (pOf edgeCap rTq24 rRq24) wrTq24.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq24_rGq25_0 : edgeOk2 (kσ rRq24 rGq25 wrRq24.S0) rRq24 rGq25 (pOf edgeCap rRq24 rGq25) wrRq24.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq24_rGq25_3 : edgeOk2 (kσ rRq24 rGq25 wrRq24.S3) rRq24 rGq25 (pOf edgeCap rRq24 rGq25) wrRq24.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq24_rTq25_6 : edgeOk2 (kσ rRq24 rTq25 wrRq24.S6) rRq24 rTq25 (pOf edgeCap rRq24 rTq25) wrRq24.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq25_rRq25_0 : edgeOk2 (kσ rTq25 rRq25 wrTq25.S0) rTq25 rRq25 (pOf edgeCap rTq25 rRq25) wrTq25.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq25_rGq26_0 : edgeOk2 (kσ rRq25 rGq26 wrRq25.S0) rRq25 rGq26 (pOf edgeCap rRq25 rGq26) wrRq25.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq25_rGq26_3 : edgeOk2 (kσ rRq25 rGq26 wrRq25.S3) rRq25 rGq26 (pOf edgeCap rRq25 rGq26) wrRq25.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq25_rTq26_6 : edgeOk2 (kσ rRq25 rTq26 wrRq25.S6) rRq25 rTq26 (pOf edgeCap rRq25 rTq26) wrRq25.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq26_rRq26_0 : edgeOk2 (kσ rTq26 rRq26 wrTq26.S0) rTq26 rRq26 (pOf edgeCap rTq26 rRq26) wrTq26.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq26_rGq27_0 : edgeOk2 (kσ rRq26 rGq27 wrRq26.S0) rRq26 rGq27 (pOf edgeCap rRq26 rGq27) wrRq26.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq26_rGq27_3 : edgeOk2 (kσ rRq26 rGq27 wrRq26.S3) rRq26 rGq27 (pOf edgeCap rRq26 rGq27) wrRq26.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq26_rTq27_6 : edgeOk2 (kσ rRq26 rTq27 wrRq26.S6) rRq26 rTq27 (pOf edgeCap rRq26 rTq27) wrRq26.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq27_rRq27_0 : edgeOk2 (kσ rTq27 rRq27 wrTq27.S0) rTq27 rRq27 (pOf edgeCap rTq27 rRq27) wrTq27.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq27_rGq28_0 : edgeOk2 (kσ rRq27 rGq28 wrRq27.S0) rRq27 rGq28 (pOf edgeCap rRq27 rGq28) wrRq27.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq27_rGq28_3 : edgeOk2 (kσ rRq27 rGq28 wrRq27.S3) rRq27 rGq28 (pOf edgeCap rRq27 rGq28) wrRq27.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq27_rTq28_6 : edgeOk2 (kσ rRq27 rTq28 wrRq27.S6) rRq27 rTq28 (pOf edgeCap rRq27 rTq28) wrRq27.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq28_rRq28_0 : edgeOk2 (kσ rTq28 rRq28 wrTq28.S0) rTq28 rRq28 (pOf edgeCap rTq28 rRq28) wrTq28.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq28_rGq29_0 : edgeOk2 (kσ rRq28 rGq29 wrRq28.S0) rRq28 rGq29 (pOf edgeCap rRq28 rGq29) wrRq28.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq28_rGq29_3 : edgeOk2 (kσ rRq28 rGq29 wrRq28.S3) rRq28 rGq29 (pOf edgeCap rRq28 rGq29) wrRq28.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq28_rTq29_6 : edgeOk2 (kσ rRq28 rTq29 wrRq28.S6) rRq28 rTq29 (pOf edgeCap rRq28 rTq29) wrRq28.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq29_rRq29_0 : edgeOk2 (kσ rTq29 rRq29 wrTq29.S0) rTq29 rRq29 (pOf edgeCap rTq29 rRq29) wrTq29.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq29_rZ12_2 : edgeOk2 (kσ rRq29 rZ12 wrRq29.S2) rRq29 rZ12 (pOf edgeCap rRq29 rZ12) wrRq29.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rRq29_rT12_5 : edgeOk2 (kσ rRq29 rT12 wrRq29.S5) rRq29 rT12 (pOf edgeCap rRq29 rT12) wrRq29.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rRq29_rG12_6 : edgeOk2 (kσ rRq29 rG12 wrRq29.S6) rRq29 rG12 (pOf edgeCap rRq29 rG12) wrRq29.S6 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
