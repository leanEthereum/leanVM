module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the head and the row's 13 `g_at`s

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wcW := run code jt cuts cW.i cW.S
sym_walk wrG0 := run code jt cuts rG0.i rG0.S
sym_walk wrT0 := run code jt cuts rT0.i rT0.S
sym_walk wrM0 := run code jt cuts rM0.i rM0.S
sym_walk wrZ0 := run code jt cuts rZ0.i rZ0.S
sym_walk wrI0 := run code jt cuts rI0.i rI0.S
sym_walk wrG1 := run code jt cuts rG1.i rG1.S
sym_walk wrT1 := run code jt cuts rT1.i rT1.S
sym_walk wrM1 := run code jt cuts rM1.i rM1.S
sym_walk wrZ1 := run code jt cuts rZ1.i rZ1.S
sym_walk wrI1 := run code jt cuts rI1.i rI1.S
sym_walk wrG2 := run code jt cuts rG2.i rG2.S
sym_walk wrT2 := run code jt cuts rT2.i rT2.S
sym_walk wrM2 := run code jt cuts rM2.i rM2.S
sym_walk wrZ2 := run code jt cuts rZ2.i rZ2.S
sym_walk wrI2 := run code jt cuts rI2.i rI2.S
sym_walk wrG3 := run code jt cuts rG3.i rG3.S
sym_walk wrT3 := run code jt cuts rT3.i rT3.S
sym_walk wrM3 := run code jt cuts rM3.i rM3.S
sym_walk wrZ3 := run code jt cuts rZ3.i rZ3.S
sym_walk wrI3 := run code jt cuts rI3.i rI3.S
sym_walk wrG4 := run code jt cuts rG4.i rG4.S
sym_walk wrT4 := run code jt cuts rT4.i rT4.S
sym_walk wrM4 := run code jt cuts rM4.i rM4.S
sym_walk wrZ4 := run code jt cuts rZ4.i rZ4.S
sym_walk wrI4 := run code jt cuts rI4.i rI4.S
sym_walk wrG5 := run code jt cuts rG5.i rG5.S
sym_walk wrT5 := run code jt cuts rT5.i rT5.S
sym_walk wrM5 := run code jt cuts rM5.i rM5.S
sym_walk wrZ5 := run code jt cuts rZ5.i rZ5.S
sym_walk wrI5 := run code jt cuts rI5.i rI5.S
sym_walk wrG6 := run code jt cuts rG6.i rG6.S
sym_walk wrT6 := run code jt cuts rT6.i rT6.S
sym_walk wrM6 := run code jt cuts rM6.i rM6.S
sym_walk wrZ6 := run code jt cuts rZ6.i rZ6.S
sym_walk wrI6 := run code jt cuts rI6.i rI6.S
sym_walk wrG7 := run code jt cuts rG7.i rG7.S
sym_walk wrT7 := run code jt cuts rT7.i rT7.S
sym_walk wrM7 := run code jt cuts rM7.i rM7.S
sym_walk wrZ7 := run code jt cuts rZ7.i rZ7.S
sym_walk wrI7 := run code jt cuts rI7.i rI7.S
sym_walk wrG8 := run code jt cuts rG8.i rG8.S
sym_walk wrT8 := run code jt cuts rT8.i rT8.S
sym_walk wrM8 := run code jt cuts rM8.i rM8.S
sym_walk wrZ8 := run code jt cuts rZ8.i rZ8.S
sym_walk wrI8 := run code jt cuts rI8.i rI8.S
sym_walk wrG9 := run code jt cuts rG9.i rG9.S
sym_walk wrT9 := run code jt cuts rT9.i rT9.S
sym_walk wrM9 := run code jt cuts rM9.i rM9.S
sym_walk wrZ9 := run code jt cuts rZ9.i rZ9.S
sym_walk wrI9 := run code jt cuts rI9.i rI9.S
sym_walk wrG10 := run code jt cuts rG10.i rG10.S
sym_walk wrT10 := run code jt cuts rT10.i rT10.S
sym_walk wrM10 := run code jt cuts rM10.i rM10.S
sym_walk wrZ10 := run code jt cuts rZ10.i rZ10.S
sym_walk wrI10 := run code jt cuts rI10.i rI10.S
sym_walk wrG11 := run code jt cuts rG11.i rG11.S
sym_walk wrT11 := run code jt cuts rT11.i rT11.S
sym_walk wrM11 := run code jt cuts rM11.i rM11.S
sym_walk wrZ11 := run code jt cuts rZ11.i rZ11.S
sym_walk wrI11 := run code jt cuts rI11.i rI11.S
sym_walk wrG12 := run code jt cuts rG12.i rG12.S
sym_walk wrT12 := run code jt cuts rT12.i rT12.S
sym_walk wrM12 := run code jt cuts rM12.i rM12.S
sym_walk wrZ12 := run code jt cuts rZ12.i rZ12.S
sym_walk wrI12 := run code jt cuts rI12.i rI12.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_cW_rZ0_10 : edgeOk2 (kσ cW rZ0 wcW.S10) cW rZ0 (pOf edgeCap cW rZ0) wcW.S10 dirtyAll = true := by
  decide +kernel
theorem edge_cW_rT0_13 : edgeOk2 (kσ cW rT0 wcW.S13) cW rT0 (pOf edgeCap cW rT0) wcW.S13 dirtyAll = true := by
  decide +kernel
theorem edge_cW_rG0_14 : edgeOk2 (kσ cW rG0 wcW.S14) cW rG0 (pOf edgeCap cW rG0) wcW.S14 dirtyAll = true := by
  decide +kernel
theorem edge_cW_rZ0_22 : edgeOk2 (kσ cW rZ0 wcW.S22) cW rZ0 (pOf edgeCap cW rZ0) wcW.S22 dirtyAll = true := by
  decide +kernel
theorem edge_cW_rT0_25 : edgeOk2 (kσ cW rT0 wcW.S25) cW rT0 (pOf edgeCap cW rT0) wcW.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cW_rG0_26 : edgeOk2 (kσ cW rG0 wcW.S26) cW rG0 (pOf edgeCap cW rG0) wcW.S26 dirtyAll = true := by
  decide +kernel
theorem edge_rG0_rZ1_2 : edgeOk2 (kσ rG0 rZ1 wrG0.S2) rG0 rZ1 (pOf edgeCap rG0 rZ1) wrG0.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG0_rT1_5 : edgeOk2 (kσ rG0 rT1 wrG0.S5) rG0 rT1 (pOf edgeCap rG0 rT1) wrG0.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG0_rG1_6 : edgeOk2 (kσ rG0 rG1 wrG0.S6) rG0 rG1 (pOf edgeCap rG0 rG1) wrG0.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM0_rZ1_2 : edgeOk2 (kσ rM0 rZ1 wrM0.S2) rM0 rZ1 (pOf edgeCap rM0 rZ1) wrM0.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rM0_rT1_5 : edgeOk2 (kσ rM0 rT1 wrM0.S5) rM0 rT1 (pOf edgeCap rM0 rT1) wrM0.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rM0_rG1_6 : edgeOk2 (kσ rM0 rG1 wrM0.S6) rM0 rG1 (pOf edgeCap rM0 rG1) wrM0.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ0_rZ1_2 : edgeOk2 (kσ rZ0 rZ1 wrZ0.S2) rZ0 rZ1 (pOf edgeCap rZ0 rZ1) wrZ0.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rZ0_rT1_5 : edgeOk2 (kσ rZ0 rT1 wrZ0.S5) rZ0 rT1 (pOf edgeCap rZ0 rT1) wrZ0.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rZ0_rG1_6 : edgeOk2 (kσ rZ0 rG1 wrZ0.S6) rZ0 rG1 (pOf edgeCap rZ0 rG1) wrZ0.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI0_rZ0_1 : edgeOk2 (kσ rI0 rZ0 wrI0.S1) rI0 rZ0 (pOf edgeCap rI0 rZ0) wrI0.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI0_rT0_4 : edgeOk2 (kσ rI0 rT0 wrI0.S4) rI0 rT0 (pOf edgeCap rI0 rT0) wrI0.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG1_rZ2_2 : edgeOk2 (kσ rG1 rZ2 wrG1.S2) rG1 rZ2 (pOf edgeCap rG1 rZ2) wrG1.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG1_rT2_5 : edgeOk2 (kσ rG1 rT2 wrG1.S5) rG1 rT2 (pOf edgeCap rG1 rT2) wrG1.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG1_rG2_6 : edgeOk2 (kσ rG1 rG2 wrG1.S6) rG1 rG2 (pOf edgeCap rG1 rG2) wrG1.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM1_rG2_0 : edgeOk2 (kσ rM1 rG2 wrM1.S0) rM1 rG2 (pOf edgeCap rM1 rG2) wrM1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM1_rZ2_3 : edgeOk2 (kσ rM1 rZ2 wrM1.S3) rM1 rZ2 (pOf edgeCap rM1 rZ2) wrM1.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM1_rT2_6 : edgeOk2 (kσ rM1 rT2 wrM1.S6) rM1 rT2 (pOf edgeCap rM1 rT2) wrM1.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ1_rG2_0 : edgeOk2 (kσ rZ1 rG2 wrZ1.S0) rZ1 rG2 (pOf edgeCap rZ1 rG2) wrZ1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ1_rZ2_3 : edgeOk2 (kσ rZ1 rZ2 wrZ1.S3) rZ1 rZ2 (pOf edgeCap rZ1 rZ2) wrZ1.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ1_rT2_6 : edgeOk2 (kσ rZ1 rT2 wrZ1.S6) rZ1 rT2 (pOf edgeCap rZ1 rT2) wrZ1.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI1_rZ1_1 : edgeOk2 (kσ rI1 rZ1 wrI1.S1) rI1 rZ1 (pOf edgeCap rI1 rZ1) wrI1.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI1_rT1_4 : edgeOk2 (kσ rI1 rT1 wrI1.S4) rI1 rT1 (pOf edgeCap rI1 rT1) wrI1.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG2_rZ3_2 : edgeOk2 (kσ rG2 rZ3 wrG2.S2) rG2 rZ3 (pOf edgeCap rG2 rZ3) wrG2.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG2_rT3_5 : edgeOk2 (kσ rG2 rT3 wrG2.S5) rG2 rT3 (pOf edgeCap rG2 rT3) wrG2.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG2_rG3_6 : edgeOk2 (kσ rG2 rG3 wrG2.S6) rG2 rG3 (pOf edgeCap rG2 rG3) wrG2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM2_rG3_0 : edgeOk2 (kσ rM2 rG3 wrM2.S0) rM2 rG3 (pOf edgeCap rM2 rG3) wrM2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM2_rZ3_3 : edgeOk2 (kσ rM2 rZ3 wrM2.S3) rM2 rZ3 (pOf edgeCap rM2 rZ3) wrM2.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM2_rT3_6 : edgeOk2 (kσ rM2 rT3 wrM2.S6) rM2 rT3 (pOf edgeCap rM2 rT3) wrM2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ2_rG3_0 : edgeOk2 (kσ rZ2 rG3 wrZ2.S0) rZ2 rG3 (pOf edgeCap rZ2 rG3) wrZ2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ2_rZ3_3 : edgeOk2 (kσ rZ2 rZ3 wrZ2.S3) rZ2 rZ3 (pOf edgeCap rZ2 rZ3) wrZ2.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ2_rT3_6 : edgeOk2 (kσ rZ2 rT3 wrZ2.S6) rZ2 rT3 (pOf edgeCap rZ2 rT3) wrZ2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI2_rZ2_1 : edgeOk2 (kσ rI2 rZ2 wrI2.S1) rI2 rZ2 (pOf edgeCap rI2 rZ2) wrI2.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI2_rT2_4 : edgeOk2 (kσ rI2 rT2 wrI2.S4) rI2 rT2 (pOf edgeCap rI2 rT2) wrI2.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG3_rZ4_2 : edgeOk2 (kσ rG3 rZ4 wrG3.S2) rG3 rZ4 (pOf edgeCap rG3 rZ4) wrG3.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG3_rT4_5 : edgeOk2 (kσ rG3 rT4 wrG3.S5) rG3 rT4 (pOf edgeCap rG3 rT4) wrG3.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG3_rG4_6 : edgeOk2 (kσ rG3 rG4 wrG3.S6) rG3 rG4 (pOf edgeCap rG3 rG4) wrG3.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM3_rG4_0 : edgeOk2 (kσ rM3 rG4 wrM3.S0) rM3 rG4 (pOf edgeCap rM3 rG4) wrM3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM3_rZ4_3 : edgeOk2 (kσ rM3 rZ4 wrM3.S3) rM3 rZ4 (pOf edgeCap rM3 rZ4) wrM3.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM3_rT4_6 : edgeOk2 (kσ rM3 rT4 wrM3.S6) rM3 rT4 (pOf edgeCap rM3 rT4) wrM3.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ3_rG4_0 : edgeOk2 (kσ rZ3 rG4 wrZ3.S0) rZ3 rG4 (pOf edgeCap rZ3 rG4) wrZ3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ3_rZ4_3 : edgeOk2 (kσ rZ3 rZ4 wrZ3.S3) rZ3 rZ4 (pOf edgeCap rZ3 rZ4) wrZ3.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ3_rT4_6 : edgeOk2 (kσ rZ3 rT4 wrZ3.S6) rZ3 rT4 (pOf edgeCap rZ3 rT4) wrZ3.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI3_rZ3_1 : edgeOk2 (kσ rI3 rZ3 wrI3.S1) rI3 rZ3 (pOf edgeCap rI3 rZ3) wrI3.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI3_rT3_4 : edgeOk2 (kσ rI3 rT3 wrI3.S4) rI3 rT3 (pOf edgeCap rI3 rT3) wrI3.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG4_rZ5_2 : edgeOk2 (kσ rG4 rZ5 wrG4.S2) rG4 rZ5 (pOf edgeCap rG4 rZ5) wrG4.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG4_rT5_5 : edgeOk2 (kσ rG4 rT5 wrG4.S5) rG4 rT5 (pOf edgeCap rG4 rT5) wrG4.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG4_rG5_6 : edgeOk2 (kσ rG4 rG5 wrG4.S6) rG4 rG5 (pOf edgeCap rG4 rG5) wrG4.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM4_rG5_0 : edgeOk2 (kσ rM4 rG5 wrM4.S0) rM4 rG5 (pOf edgeCap rM4 rG5) wrM4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM4_rZ5_3 : edgeOk2 (kσ rM4 rZ5 wrM4.S3) rM4 rZ5 (pOf edgeCap rM4 rZ5) wrM4.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM4_rT5_6 : edgeOk2 (kσ rM4 rT5 wrM4.S6) rM4 rT5 (pOf edgeCap rM4 rT5) wrM4.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ4_rG5_0 : edgeOk2 (kσ rZ4 rG5 wrZ4.S0) rZ4 rG5 (pOf edgeCap rZ4 rG5) wrZ4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ4_rZ5_3 : edgeOk2 (kσ rZ4 rZ5 wrZ4.S3) rZ4 rZ5 (pOf edgeCap rZ4 rZ5) wrZ4.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ4_rT5_6 : edgeOk2 (kσ rZ4 rT5 wrZ4.S6) rZ4 rT5 (pOf edgeCap rZ4 rT5) wrZ4.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI4_rZ4_1 : edgeOk2 (kσ rI4 rZ4 wrI4.S1) rI4 rZ4 (pOf edgeCap rI4 rZ4) wrI4.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI4_rT4_4 : edgeOk2 (kσ rI4 rT4 wrI4.S4) rI4 rT4 (pOf edgeCap rI4 rT4) wrI4.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG5_rZ6_2 : edgeOk2 (kσ rG5 rZ6 wrG5.S2) rG5 rZ6 (pOf edgeCap rG5 rZ6) wrG5.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG5_rT6_5 : edgeOk2 (kσ rG5 rT6 wrG5.S5) rG5 rT6 (pOf edgeCap rG5 rT6) wrG5.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG5_rG6_6 : edgeOk2 (kσ rG5 rG6 wrG5.S6) rG5 rG6 (pOf edgeCap rG5 rG6) wrG5.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM5_rG6_0 : edgeOk2 (kσ rM5 rG6 wrM5.S0) rM5 rG6 (pOf edgeCap rM5 rG6) wrM5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM5_rZ6_3 : edgeOk2 (kσ rM5 rZ6 wrM5.S3) rM5 rZ6 (pOf edgeCap rM5 rZ6) wrM5.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM5_rT6_6 : edgeOk2 (kσ rM5 rT6 wrM5.S6) rM5 rT6 (pOf edgeCap rM5 rT6) wrM5.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ5_rG6_0 : edgeOk2 (kσ rZ5 rG6 wrZ5.S0) rZ5 rG6 (pOf edgeCap rZ5 rG6) wrZ5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ5_rZ6_3 : edgeOk2 (kσ rZ5 rZ6 wrZ5.S3) rZ5 rZ6 (pOf edgeCap rZ5 rZ6) wrZ5.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ5_rT6_6 : edgeOk2 (kσ rZ5 rT6 wrZ5.S6) rZ5 rT6 (pOf edgeCap rZ5 rT6) wrZ5.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI5_rZ5_1 : edgeOk2 (kσ rI5 rZ5 wrI5.S1) rI5 rZ5 (pOf edgeCap rI5 rZ5) wrI5.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI5_rT5_4 : edgeOk2 (kσ rI5 rT5 wrI5.S4) rI5 rT5 (pOf edgeCap rI5 rT5) wrI5.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG6_rZ7_2 : edgeOk2 (kσ rG6 rZ7 wrG6.S2) rG6 rZ7 (pOf edgeCap rG6 rZ7) wrG6.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG6_rT7_5 : edgeOk2 (kσ rG6 rT7 wrG6.S5) rG6 rT7 (pOf edgeCap rG6 rT7) wrG6.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG6_rG7_6 : edgeOk2 (kσ rG6 rG7 wrG6.S6) rG6 rG7 (pOf edgeCap rG6 rG7) wrG6.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM6_rG7_0 : edgeOk2 (kσ rM6 rG7 wrM6.S0) rM6 rG7 (pOf edgeCap rM6 rG7) wrM6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM6_rZ7_3 : edgeOk2 (kσ rM6 rZ7 wrM6.S3) rM6 rZ7 (pOf edgeCap rM6 rZ7) wrM6.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM6_rT7_6 : edgeOk2 (kσ rM6 rT7 wrM6.S6) rM6 rT7 (pOf edgeCap rM6 rT7) wrM6.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ6_rG7_0 : edgeOk2 (kσ rZ6 rG7 wrZ6.S0) rZ6 rG7 (pOf edgeCap rZ6 rG7) wrZ6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ6_rZ7_3 : edgeOk2 (kσ rZ6 rZ7 wrZ6.S3) rZ6 rZ7 (pOf edgeCap rZ6 rZ7) wrZ6.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ6_rT7_6 : edgeOk2 (kσ rZ6 rT7 wrZ6.S6) rZ6 rT7 (pOf edgeCap rZ6 rT7) wrZ6.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI6_rZ6_1 : edgeOk2 (kσ rI6 rZ6 wrI6.S1) rI6 rZ6 (pOf edgeCap rI6 rZ6) wrI6.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI6_rT6_4 : edgeOk2 (kσ rI6 rT6 wrI6.S4) rI6 rT6 (pOf edgeCap rI6 rT6) wrI6.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG7_rZ8_2 : edgeOk2 (kσ rG7 rZ8 wrG7.S2) rG7 rZ8 (pOf edgeCap rG7 rZ8) wrG7.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG7_rT8_5 : edgeOk2 (kσ rG7 rT8 wrG7.S5) rG7 rT8 (pOf edgeCap rG7 rT8) wrG7.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG7_rG8_6 : edgeOk2 (kσ rG7 rG8 wrG7.S6) rG7 rG8 (pOf edgeCap rG7 rG8) wrG7.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM7_rG8_0 : edgeOk2 (kσ rM7 rG8 wrM7.S0) rM7 rG8 (pOf edgeCap rM7 rG8) wrM7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM7_rZ8_3 : edgeOk2 (kσ rM7 rZ8 wrM7.S3) rM7 rZ8 (pOf edgeCap rM7 rZ8) wrM7.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM7_rT8_6 : edgeOk2 (kσ rM7 rT8 wrM7.S6) rM7 rT8 (pOf edgeCap rM7 rT8) wrM7.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ7_rG8_0 : edgeOk2 (kσ rZ7 rG8 wrZ7.S0) rZ7 rG8 (pOf edgeCap rZ7 rG8) wrZ7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ7_rZ8_3 : edgeOk2 (kσ rZ7 rZ8 wrZ7.S3) rZ7 rZ8 (pOf edgeCap rZ7 rZ8) wrZ7.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ7_rT8_6 : edgeOk2 (kσ rZ7 rT8 wrZ7.S6) rZ7 rT8 (pOf edgeCap rZ7 rT8) wrZ7.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI7_rZ7_1 : edgeOk2 (kσ rI7 rZ7 wrI7.S1) rI7 rZ7 (pOf edgeCap rI7 rZ7) wrI7.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI7_rT7_4 : edgeOk2 (kσ rI7 rT7 wrI7.S4) rI7 rT7 (pOf edgeCap rI7 rT7) wrI7.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG8_rZ9_2 : edgeOk2 (kσ rG8 rZ9 wrG8.S2) rG8 rZ9 (pOf edgeCap rG8 rZ9) wrG8.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG8_rT9_5 : edgeOk2 (kσ rG8 rT9 wrG8.S5) rG8 rT9 (pOf edgeCap rG8 rT9) wrG8.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG8_rG9_6 : edgeOk2 (kσ rG8 rG9 wrG8.S6) rG8 rG9 (pOf edgeCap rG8 rG9) wrG8.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM8_rG9_0 : edgeOk2 (kσ rM8 rG9 wrM8.S0) rM8 rG9 (pOf edgeCap rM8 rG9) wrM8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM8_rZ9_3 : edgeOk2 (kσ rM8 rZ9 wrM8.S3) rM8 rZ9 (pOf edgeCap rM8 rZ9) wrM8.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM8_rT9_6 : edgeOk2 (kσ rM8 rT9 wrM8.S6) rM8 rT9 (pOf edgeCap rM8 rT9) wrM8.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ8_rG9_0 : edgeOk2 (kσ rZ8 rG9 wrZ8.S0) rZ8 rG9 (pOf edgeCap rZ8 rG9) wrZ8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ8_rZ9_3 : edgeOk2 (kσ rZ8 rZ9 wrZ8.S3) rZ8 rZ9 (pOf edgeCap rZ8 rZ9) wrZ8.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ8_rT9_6 : edgeOk2 (kσ rZ8 rT9 wrZ8.S6) rZ8 rT9 (pOf edgeCap rZ8 rT9) wrZ8.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI8_rZ8_1 : edgeOk2 (kσ rI8 rZ8 wrI8.S1) rI8 rZ8 (pOf edgeCap rI8 rZ8) wrI8.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI8_rT8_4 : edgeOk2 (kσ rI8 rT8 wrI8.S4) rI8 rT8 (pOf edgeCap rI8 rT8) wrI8.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG9_rZ10_2 : edgeOk2 (kσ rG9 rZ10 wrG9.S2) rG9 rZ10 (pOf edgeCap rG9 rZ10) wrG9.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG9_rT10_5 : edgeOk2 (kσ rG9 rT10 wrG9.S5) rG9 rT10 (pOf edgeCap rG9 rT10) wrG9.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG9_rG10_6 : edgeOk2 (kσ rG9 rG10 wrG9.S6) rG9 rG10 (pOf edgeCap rG9 rG10) wrG9.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM9_rG10_0 : edgeOk2 (kσ rM9 rG10 wrM9.S0) rM9 rG10 (pOf edgeCap rM9 rG10) wrM9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM9_rZ10_3 : edgeOk2 (kσ rM9 rZ10 wrM9.S3) rM9 rZ10 (pOf edgeCap rM9 rZ10) wrM9.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM9_rT10_6 : edgeOk2 (kσ rM9 rT10 wrM9.S6) rM9 rT10 (pOf edgeCap rM9 rT10) wrM9.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ9_rG10_0 : edgeOk2 (kσ rZ9 rG10 wrZ9.S0) rZ9 rG10 (pOf edgeCap rZ9 rG10) wrZ9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ9_rZ10_3 : edgeOk2 (kσ rZ9 rZ10 wrZ9.S3) rZ9 rZ10 (pOf edgeCap rZ9 rZ10) wrZ9.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ9_rT10_6 : edgeOk2 (kσ rZ9 rT10 wrZ9.S6) rZ9 rT10 (pOf edgeCap rZ9 rT10) wrZ9.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI9_rZ9_1 : edgeOk2 (kσ rI9 rZ9 wrI9.S1) rI9 rZ9 (pOf edgeCap rI9 rZ9) wrI9.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI9_rT9_4 : edgeOk2 (kσ rI9 rT9 wrI9.S4) rI9 rT9 (pOf edgeCap rI9 rT9) wrI9.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG10_rZ11_2 : edgeOk2 (kσ rG10 rZ11 wrG10.S2) rG10 rZ11 (pOf edgeCap rG10 rZ11) wrG10.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rG10_rT11_5 : edgeOk2 (kσ rG10 rT11 wrG10.S5) rG10 rT11 (pOf edgeCap rG10 rT11) wrG10.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rG10_rG11_6 : edgeOk2 (kσ rG10 rG11 wrG10.S6) rG10 rG11 (pOf edgeCap rG10 rG11) wrG10.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rM10_rG11_0 : edgeOk2 (kσ rM10 rG11 wrM10.S0) rM10 rG11 (pOf edgeCap rM10 rG11) wrM10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM10_rZ11_3 : edgeOk2 (kσ rM10 rZ11 wrM10.S3) rM10 rZ11 (pOf edgeCap rM10 rZ11) wrM10.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rM10_rT11_6 : edgeOk2 (kσ rM10 rT11 wrM10.S6) rM10 rT11 (pOf edgeCap rM10 rT11) wrM10.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rZ10_rG11_0 : edgeOk2 (kσ rZ10 rG11 wrZ10.S0) rZ10 rG11 (pOf edgeCap rZ10 rG11) wrZ10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ10_rZ11_3 : edgeOk2 (kσ rZ10 rZ11 wrZ10.S3) rZ10 rZ11 (pOf edgeCap rZ10 rZ11) wrZ10.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rZ10_rT11_6 : edgeOk2 (kσ rZ10 rT11 wrZ10.S6) rZ10 rT11 (pOf edgeCap rZ10 rT11) wrZ10.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rI10_rZ10_1 : edgeOk2 (kσ rI10 rZ10 wrI10.S1) rI10 rZ10 (pOf edgeCap rI10 rZ10) wrI10.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI10_rT10_4 : edgeOk2 (kσ rI10 rT10 wrI10.S4) rI10 rT10 (pOf edgeCap rI10 rT10) wrI10.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rG11_rWin_0 : edgeOk2 (kσ rG11 rWin wrG11.S0) rG11 rWin (pOf edgeCap rG11 rWin) wrG11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rM11_rWin_0 : edgeOk2 (kσ rM11 rWin wrM11.S0) rM11 rWin (pOf edgeCap rM11 rWin) wrM11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rZ11_rWin_0 : edgeOk2 (kσ rZ11 rWin wrZ11.S0) rZ11 rWin (pOf edgeCap rZ11 rWin) wrZ11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rI11_rZ11_1 : edgeOk2 (kσ rI11 rZ11 wrI11.S1) rI11 rZ11 (pOf edgeCap rI11 rZ11) wrI11.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI11_rT11_4 : edgeOk2 (kσ rI11 rT11 wrI11.S4) rI11 rT11 (pOf edgeCap rI11 rT11) wrI11.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rI12_rZ12_1 : edgeOk2 (kσ rI12 rZ12 wrI12.S1) rI12 rZ12 (pOf edgeCap rI12 rZ12) wrI12.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rI12_rT12_4 : edgeOk2 (kσ rI12 rT12 wrI12.S4) rI12 rT12 (pOf edgeCap rI12 rT12) wrI12.S4 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
