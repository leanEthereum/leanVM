module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the windows, the `memcpy`s' returns and the `r[]` `g_at`s' loads of `gpow[i]` and `OnceLock::initialize`'s returns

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

sym_walk wrWin := run code jt cuts rWin.i rWin.S
sym_walk wrWi := run code jt cuts rWi.i (withWin rWi.S)
sym_walk wrWo := run code jt cuts rWo.i (withWin rWo.S)
sym_walk wrC2 := run code jt cuts rC2.i rC2.S
sym_walk wrGq0 := run code jt cuts rGq0.i rGq0.S
sym_walk wrGq1 := run code jt cuts rGq1.i rGq1.S
sym_walk wrGq2 := run code jt cuts rGq2.i rGq2.S
sym_walk wrGq3 := run code jt cuts rGq3.i rGq3.S
sym_walk wrGq4 := run code jt cuts rGq4.i rGq4.S
sym_walk wrGq5 := run code jt cuts rGq5.i rGq5.S
sym_walk wrGq6 := run code jt cuts rGq6.i rGq6.S
sym_walk wrGq7 := run code jt cuts rGq7.i rGq7.S
sym_walk wrGq8 := run code jt cuts rGq8.i rGq8.S
sym_walk wrGq9 := run code jt cuts rGq9.i rGq9.S
sym_walk wrGq10 := run code jt cuts rGq10.i rGq10.S
sym_walk wrGq11 := run code jt cuts rGq11.i rGq11.S
sym_walk wrGq12 := run code jt cuts rGq12.i rGq12.S
sym_walk wrGq13 := run code jt cuts rGq13.i rGq13.S
sym_walk wrGq14 := run code jt cuts rGq14.i rGq14.S
sym_walk wrGq15 := run code jt cuts rGq15.i rGq15.S
sym_walk wrGq16 := run code jt cuts rGq16.i rGq16.S
sym_walk wrGq17 := run code jt cuts rGq17.i rGq17.S
sym_walk wrGq18 := run code jt cuts rGq18.i rGq18.S
sym_walk wrGq19 := run code jt cuts rGq19.i rGq19.S
sym_walk wrGq20 := run code jt cuts rGq20.i rGq20.S
sym_walk wrGq21 := run code jt cuts rGq21.i rGq21.S
sym_walk wrGq22 := run code jt cuts rGq22.i rGq22.S
sym_walk wrGq23 := run code jt cuts rGq23.i rGq23.S
sym_walk wrGq24 := run code jt cuts rGq24.i rGq24.S
sym_walk wrGq25 := run code jt cuts rGq25.i rGq25.S
sym_walk wrGq26 := run code jt cuts rGq26.i rGq26.S
sym_walk wrGq27 := run code jt cuts rGq27.i rGq27.S
sym_walk wrGq28 := run code jt cuts rGq28.i rGq28.S
sym_walk wrGq29 := run code jt cuts rGq29.i rGq29.S
sym_walk wrIq0 := run code jt cuts rIq0.i rIq0.S
sym_walk wrIq1 := run code jt cuts rIq1.i rIq1.S
sym_walk wrIq2 := run code jt cuts rIq2.i rIq2.S
sym_walk wrIq3 := run code jt cuts rIq3.i rIq3.S
sym_walk wrIq4 := run code jt cuts rIq4.i rIq4.S
sym_walk wrIq5 := run code jt cuts rIq5.i rIq5.S
sym_walk wrIq6 := run code jt cuts rIq6.i rIq6.S
sym_walk wrIq7 := run code jt cuts rIq7.i rIq7.S
sym_walk wrIq8 := run code jt cuts rIq8.i rIq8.S
sym_walk wrIq9 := run code jt cuts rIq9.i rIq9.S
sym_walk wrIq10 := run code jt cuts rIq10.i rIq10.S
sym_walk wrIq11 := run code jt cuts rIq11.i rIq11.S
sym_walk wrIq12 := run code jt cuts rIq12.i rIq12.S
sym_walk wrIq13 := run code jt cuts rIq13.i rIq13.S
sym_walk wrIq14 := run code jt cuts rIq14.i rIq14.S
sym_walk wrIq15 := run code jt cuts rIq15.i rIq15.S
sym_walk wrIq16 := run code jt cuts rIq16.i rIq16.S
sym_walk wrIq17 := run code jt cuts rIq17.i rIq17.S
sym_walk wrIq18 := run code jt cuts rIq18.i rIq18.S
sym_walk wrIq19 := run code jt cuts rIq19.i rIq19.S
sym_walk wrIq20 := run code jt cuts rIq20.i rIq20.S
sym_walk wrIq21 := run code jt cuts rIq21.i rIq21.S
sym_walk wrIq22 := run code jt cuts rIq22.i rIq22.S
sym_walk wrIq23 := run code jt cuts rIq23.i rIq23.S
sym_walk wrIq24 := run code jt cuts rIq24.i rIq24.S
sym_walk wrIq25 := run code jt cuts rIq25.i rIq25.S
sym_walk wrIq26 := run code jt cuts rIq26.i rIq26.S
sym_walk wrIq27 := run code jt cuts rIq27.i rIq27.S
sym_walk wrIq28 := run code jt cuts rIq28.i rIq28.S
sym_walk wrIq29 := run code jt cuts rIq29.i rIq29.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rWin_rWi_0 : edgeOk2 (kσ rWin rWi wrWin.S0) rWin rWi (pOf edgeCap rWin rWi) wrWin.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rWi_rWo_0 : edgeOk2 (kσ rWi rWo wrWi.S0) rWi rWo (pOf edgeCap rWi rWo) wrWi.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rC2_rGq0_0 : edgeOk2 (kσ rC2 rGq0 wrC2.S0) rC2 rGq0 (pOf edgeCap rC2 rGq0) wrC2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rC2_rGq0_3 : edgeOk2 (kσ rC2 rGq0 wrC2.S3) rC2 rGq0 (pOf edgeCap rC2 rGq0) wrC2.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rC2_rTq0_6 : edgeOk2 (kσ rC2 rTq0 wrC2.S6) rC2 rTq0 (pOf edgeCap rC2 rTq0) wrC2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq0_rGq1_0 : edgeOk2 (kσ rGq0 rGq1 wrGq0.S0) rGq0 rGq1 (pOf edgeCap rGq0 rGq1) wrGq0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq0_rGq1_3 : edgeOk2 (kσ rGq0 rGq1 wrGq0.S3) rGq0 rGq1 (pOf edgeCap rGq0 rGq1) wrGq0.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq0_rTq1_6 : edgeOk2 (kσ rGq0 rTq1 wrGq0.S6) rGq0 rTq1 (pOf edgeCap rGq0 rTq1) wrGq0.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq1_rGq2_0 : edgeOk2 (kσ rGq1 rGq2 wrGq1.S0) rGq1 rGq2 (pOf edgeCap rGq1 rGq2) wrGq1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq1_rGq2_3 : edgeOk2 (kσ rGq1 rGq2 wrGq1.S3) rGq1 rGq2 (pOf edgeCap rGq1 rGq2) wrGq1.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq1_rTq2_6 : edgeOk2 (kσ rGq1 rTq2 wrGq1.S6) rGq1 rTq2 (pOf edgeCap rGq1 rTq2) wrGq1.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq2_rGq3_0 : edgeOk2 (kσ rGq2 rGq3 wrGq2.S0) rGq2 rGq3 (pOf edgeCap rGq2 rGq3) wrGq2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq2_rGq3_3 : edgeOk2 (kσ rGq2 rGq3 wrGq2.S3) rGq2 rGq3 (pOf edgeCap rGq2 rGq3) wrGq2.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq2_rTq3_6 : edgeOk2 (kσ rGq2 rTq3 wrGq2.S6) rGq2 rTq3 (pOf edgeCap rGq2 rTq3) wrGq2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq3_rGq4_0 : edgeOk2 (kσ rGq3 rGq4 wrGq3.S0) rGq3 rGq4 (pOf edgeCap rGq3 rGq4) wrGq3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq3_rGq4_3 : edgeOk2 (kσ rGq3 rGq4 wrGq3.S3) rGq3 rGq4 (pOf edgeCap rGq3 rGq4) wrGq3.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq3_rTq4_6 : edgeOk2 (kσ rGq3 rTq4 wrGq3.S6) rGq3 rTq4 (pOf edgeCap rGq3 rTq4) wrGq3.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq4_rGq5_0 : edgeOk2 (kσ rGq4 rGq5 wrGq4.S0) rGq4 rGq5 (pOf edgeCap rGq4 rGq5) wrGq4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq4_rGq5_3 : edgeOk2 (kσ rGq4 rGq5 wrGq4.S3) rGq4 rGq5 (pOf edgeCap rGq4 rGq5) wrGq4.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq4_rTq5_6 : edgeOk2 (kσ rGq4 rTq5 wrGq4.S6) rGq4 rTq5 (pOf edgeCap rGq4 rTq5) wrGq4.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq5_rGq6_0 : edgeOk2 (kσ rGq5 rGq6 wrGq5.S0) rGq5 rGq6 (pOf edgeCap rGq5 rGq6) wrGq5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq5_rGq6_3 : edgeOk2 (kσ rGq5 rGq6 wrGq5.S3) rGq5 rGq6 (pOf edgeCap rGq5 rGq6) wrGq5.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq5_rTq6_6 : edgeOk2 (kσ rGq5 rTq6 wrGq5.S6) rGq5 rTq6 (pOf edgeCap rGq5 rTq6) wrGq5.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq6_rGq7_0 : edgeOk2 (kσ rGq6 rGq7 wrGq6.S0) rGq6 rGq7 (pOf edgeCap rGq6 rGq7) wrGq6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq6_rGq7_3 : edgeOk2 (kσ rGq6 rGq7 wrGq6.S3) rGq6 rGq7 (pOf edgeCap rGq6 rGq7) wrGq6.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq6_rTq7_6 : edgeOk2 (kσ rGq6 rTq7 wrGq6.S6) rGq6 rTq7 (pOf edgeCap rGq6 rTq7) wrGq6.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq7_rGq8_0 : edgeOk2 (kσ rGq7 rGq8 wrGq7.S0) rGq7 rGq8 (pOf edgeCap rGq7 rGq8) wrGq7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq7_rGq8_3 : edgeOk2 (kσ rGq7 rGq8 wrGq7.S3) rGq7 rGq8 (pOf edgeCap rGq7 rGq8) wrGq7.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq7_rTq8_6 : edgeOk2 (kσ rGq7 rTq8 wrGq7.S6) rGq7 rTq8 (pOf edgeCap rGq7 rTq8) wrGq7.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq8_rGq9_0 : edgeOk2 (kσ rGq8 rGq9 wrGq8.S0) rGq8 rGq9 (pOf edgeCap rGq8 rGq9) wrGq8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq8_rGq9_3 : edgeOk2 (kσ rGq8 rGq9 wrGq8.S3) rGq8 rGq9 (pOf edgeCap rGq8 rGq9) wrGq8.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq8_rTq9_6 : edgeOk2 (kσ rGq8 rTq9 wrGq8.S6) rGq8 rTq9 (pOf edgeCap rGq8 rTq9) wrGq8.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq9_rGq10_0 : edgeOk2 (kσ rGq9 rGq10 wrGq9.S0) rGq9 rGq10 (pOf edgeCap rGq9 rGq10) wrGq9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq9_rGq10_3 : edgeOk2 (kσ rGq9 rGq10 wrGq9.S3) rGq9 rGq10 (pOf edgeCap rGq9 rGq10) wrGq9.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq9_rTq10_6 : edgeOk2 (kσ rGq9 rTq10 wrGq9.S6) rGq9 rTq10 (pOf edgeCap rGq9 rTq10) wrGq9.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq10_rGq11_0 : edgeOk2 (kσ rGq10 rGq11 wrGq10.S0) rGq10 rGq11 (pOf edgeCap rGq10 rGq11) wrGq10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq10_rGq11_3 : edgeOk2 (kσ rGq10 rGq11 wrGq10.S3) rGq10 rGq11 (pOf edgeCap rGq10 rGq11) wrGq10.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq10_rTq11_6 : edgeOk2 (kσ rGq10 rTq11 wrGq10.S6) rGq10 rTq11 (pOf edgeCap rGq10 rTq11) wrGq10.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq11_rGq12_0 : edgeOk2 (kσ rGq11 rGq12 wrGq11.S0) rGq11 rGq12 (pOf edgeCap rGq11 rGq12) wrGq11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq11_rGq12_3 : edgeOk2 (kσ rGq11 rGq12 wrGq11.S3) rGq11 rGq12 (pOf edgeCap rGq11 rGq12) wrGq11.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq11_rTq12_6 : edgeOk2 (kσ rGq11 rTq12 wrGq11.S6) rGq11 rTq12 (pOf edgeCap rGq11 rTq12) wrGq11.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq12_rGq13_0 : edgeOk2 (kσ rGq12 rGq13 wrGq12.S0) rGq12 rGq13 (pOf edgeCap rGq12 rGq13) wrGq12.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq12_rGq13_3 : edgeOk2 (kσ rGq12 rGq13 wrGq12.S3) rGq12 rGq13 (pOf edgeCap rGq12 rGq13) wrGq12.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq12_rTq13_6 : edgeOk2 (kσ rGq12 rTq13 wrGq12.S6) rGq12 rTq13 (pOf edgeCap rGq12 rTq13) wrGq12.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq13_rGq14_0 : edgeOk2 (kσ rGq13 rGq14 wrGq13.S0) rGq13 rGq14 (pOf edgeCap rGq13 rGq14) wrGq13.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq13_rGq14_3 : edgeOk2 (kσ rGq13 rGq14 wrGq13.S3) rGq13 rGq14 (pOf edgeCap rGq13 rGq14) wrGq13.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq13_rTq14_6 : edgeOk2 (kσ rGq13 rTq14 wrGq13.S6) rGq13 rTq14 (pOf edgeCap rGq13 rTq14) wrGq13.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq14_rGq15_0 : edgeOk2 (kσ rGq14 rGq15 wrGq14.S0) rGq14 rGq15 (pOf edgeCap rGq14 rGq15) wrGq14.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq14_rGq15_3 : edgeOk2 (kσ rGq14 rGq15 wrGq14.S3) rGq14 rGq15 (pOf edgeCap rGq14 rGq15) wrGq14.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq14_rTq15_6 : edgeOk2 (kσ rGq14 rTq15 wrGq14.S6) rGq14 rTq15 (pOf edgeCap rGq14 rTq15) wrGq14.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq15_rGq16_0 : edgeOk2 (kσ rGq15 rGq16 wrGq15.S0) rGq15 rGq16 (pOf edgeCap rGq15 rGq16) wrGq15.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq15_rGq16_3 : edgeOk2 (kσ rGq15 rGq16 wrGq15.S3) rGq15 rGq16 (pOf edgeCap rGq15 rGq16) wrGq15.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq15_rTq16_6 : edgeOk2 (kσ rGq15 rTq16 wrGq15.S6) rGq15 rTq16 (pOf edgeCap rGq15 rTq16) wrGq15.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq16_rGq17_0 : edgeOk2 (kσ rGq16 rGq17 wrGq16.S0) rGq16 rGq17 (pOf edgeCap rGq16 rGq17) wrGq16.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq16_rGq17_3 : edgeOk2 (kσ rGq16 rGq17 wrGq16.S3) rGq16 rGq17 (pOf edgeCap rGq16 rGq17) wrGq16.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq16_rTq17_6 : edgeOk2 (kσ rGq16 rTq17 wrGq16.S6) rGq16 rTq17 (pOf edgeCap rGq16 rTq17) wrGq16.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq17_rGq18_0 : edgeOk2 (kσ rGq17 rGq18 wrGq17.S0) rGq17 rGq18 (pOf edgeCap rGq17 rGq18) wrGq17.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq17_rGq18_3 : edgeOk2 (kσ rGq17 rGq18 wrGq17.S3) rGq17 rGq18 (pOf edgeCap rGq17 rGq18) wrGq17.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq17_rTq18_6 : edgeOk2 (kσ rGq17 rTq18 wrGq17.S6) rGq17 rTq18 (pOf edgeCap rGq17 rTq18) wrGq17.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq18_rGq19_0 : edgeOk2 (kσ rGq18 rGq19 wrGq18.S0) rGq18 rGq19 (pOf edgeCap rGq18 rGq19) wrGq18.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq18_rGq19_3 : edgeOk2 (kσ rGq18 rGq19 wrGq18.S3) rGq18 rGq19 (pOf edgeCap rGq18 rGq19) wrGq18.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq18_rTq19_6 : edgeOk2 (kσ rGq18 rTq19 wrGq18.S6) rGq18 rTq19 (pOf edgeCap rGq18 rTq19) wrGq18.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq19_rGq20_0 : edgeOk2 (kσ rGq19 rGq20 wrGq19.S0) rGq19 rGq20 (pOf edgeCap rGq19 rGq20) wrGq19.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq19_rGq20_3 : edgeOk2 (kσ rGq19 rGq20 wrGq19.S3) rGq19 rGq20 (pOf edgeCap rGq19 rGq20) wrGq19.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq19_rTq20_6 : edgeOk2 (kσ rGq19 rTq20 wrGq19.S6) rGq19 rTq20 (pOf edgeCap rGq19 rTq20) wrGq19.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq20_rGq21_0 : edgeOk2 (kσ rGq20 rGq21 wrGq20.S0) rGq20 rGq21 (pOf edgeCap rGq20 rGq21) wrGq20.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq20_rGq21_3 : edgeOk2 (kσ rGq20 rGq21 wrGq20.S3) rGq20 rGq21 (pOf edgeCap rGq20 rGq21) wrGq20.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq20_rTq21_6 : edgeOk2 (kσ rGq20 rTq21 wrGq20.S6) rGq20 rTq21 (pOf edgeCap rGq20 rTq21) wrGq20.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq21_rGq22_0 : edgeOk2 (kσ rGq21 rGq22 wrGq21.S0) rGq21 rGq22 (pOf edgeCap rGq21 rGq22) wrGq21.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq21_rGq22_3 : edgeOk2 (kσ rGq21 rGq22 wrGq21.S3) rGq21 rGq22 (pOf edgeCap rGq21 rGq22) wrGq21.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq21_rTq22_6 : edgeOk2 (kσ rGq21 rTq22 wrGq21.S6) rGq21 rTq22 (pOf edgeCap rGq21 rTq22) wrGq21.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq22_rGq23_0 : edgeOk2 (kσ rGq22 rGq23 wrGq22.S0) rGq22 rGq23 (pOf edgeCap rGq22 rGq23) wrGq22.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq22_rGq23_3 : edgeOk2 (kσ rGq22 rGq23 wrGq22.S3) rGq22 rGq23 (pOf edgeCap rGq22 rGq23) wrGq22.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq22_rTq23_6 : edgeOk2 (kσ rGq22 rTq23 wrGq22.S6) rGq22 rTq23 (pOf edgeCap rGq22 rTq23) wrGq22.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq23_rGq24_0 : edgeOk2 (kσ rGq23 rGq24 wrGq23.S0) rGq23 rGq24 (pOf edgeCap rGq23 rGq24) wrGq23.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq23_rGq24_3 : edgeOk2 (kσ rGq23 rGq24 wrGq23.S3) rGq23 rGq24 (pOf edgeCap rGq23 rGq24) wrGq23.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq23_rTq24_6 : edgeOk2 (kσ rGq23 rTq24 wrGq23.S6) rGq23 rTq24 (pOf edgeCap rGq23 rTq24) wrGq23.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq24_rGq25_0 : edgeOk2 (kσ rGq24 rGq25 wrGq24.S0) rGq24 rGq25 (pOf edgeCap rGq24 rGq25) wrGq24.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq24_rGq25_3 : edgeOk2 (kσ rGq24 rGq25 wrGq24.S3) rGq24 rGq25 (pOf edgeCap rGq24 rGq25) wrGq24.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq24_rTq25_6 : edgeOk2 (kσ rGq24 rTq25 wrGq24.S6) rGq24 rTq25 (pOf edgeCap rGq24 rTq25) wrGq24.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq25_rGq26_0 : edgeOk2 (kσ rGq25 rGq26 wrGq25.S0) rGq25 rGq26 (pOf edgeCap rGq25 rGq26) wrGq25.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq25_rGq26_3 : edgeOk2 (kσ rGq25 rGq26 wrGq25.S3) rGq25 rGq26 (pOf edgeCap rGq25 rGq26) wrGq25.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq25_rTq26_6 : edgeOk2 (kσ rGq25 rTq26 wrGq25.S6) rGq25 rTq26 (pOf edgeCap rGq25 rTq26) wrGq25.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq26_rGq27_0 : edgeOk2 (kσ rGq26 rGq27 wrGq26.S0) rGq26 rGq27 (pOf edgeCap rGq26 rGq27) wrGq26.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq26_rGq27_3 : edgeOk2 (kσ rGq26 rGq27 wrGq26.S3) rGq26 rGq27 (pOf edgeCap rGq26 rGq27) wrGq26.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq26_rTq27_6 : edgeOk2 (kσ rGq26 rTq27 wrGq26.S6) rGq26 rTq27 (pOf edgeCap rGq26 rTq27) wrGq26.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq27_rGq28_0 : edgeOk2 (kσ rGq27 rGq28 wrGq27.S0) rGq27 rGq28 (pOf edgeCap rGq27 rGq28) wrGq27.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq27_rGq28_3 : edgeOk2 (kσ rGq27 rGq28 wrGq27.S3) rGq27 rGq28 (pOf edgeCap rGq27 rGq28) wrGq27.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq27_rTq28_6 : edgeOk2 (kσ rGq27 rTq28 wrGq27.S6) rGq27 rTq28 (pOf edgeCap rGq27 rTq28) wrGq27.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq28_rGq29_0 : edgeOk2 (kσ rGq28 rGq29 wrGq28.S0) rGq28 rGq29 (pOf edgeCap rGq28 rGq29) wrGq28.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rGq28_rGq29_3 : edgeOk2 (kσ rGq28 rGq29 wrGq28.S3) rGq28 rGq29 (pOf edgeCap rGq28 rGq29) wrGq28.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rGq28_rTq29_6 : edgeOk2 (kσ rGq28 rTq29 wrGq28.S6) rGq28 rTq29 (pOf edgeCap rGq28 rTq29) wrGq28.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rGq29_rZ12_2 : edgeOk2 (kσ rGq29 rZ12 wrGq29.S2) rGq29 rZ12 (pOf edgeCap rGq29 rZ12) wrGq29.S2 dirtyAll = true := by
  decide +kernel
theorem edge_rGq29_rT12_5 : edgeOk2 (kσ rGq29 rT12 wrGq29.S5) rGq29 rT12 (pOf edgeCap rGq29 rT12) wrGq29.S5 dirtyAll = true := by
  decide +kernel
theorem edge_rGq29_rG12_6 : edgeOk2 (kσ rGq29 rG12 wrGq29.S6) rGq29 rG12 (pOf edgeCap rGq29 rG12) wrGq29.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rIq0_rGq0_1 : edgeOk2 (kσ rIq0 rGq0 wrIq0.S1) rIq0 rGq0 (pOf edgeCap rIq0 rGq0) wrIq0.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq0_rTq0_4 : edgeOk2 (kσ rIq0 rTq0 wrIq0.S4) rIq0 rTq0 (pOf edgeCap rIq0 rTq0) wrIq0.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq1_rGq1_1 : edgeOk2 (kσ rIq1 rGq1 wrIq1.S1) rIq1 rGq1 (pOf edgeCap rIq1 rGq1) wrIq1.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq1_rTq1_4 : edgeOk2 (kσ rIq1 rTq1 wrIq1.S4) rIq1 rTq1 (pOf edgeCap rIq1 rTq1) wrIq1.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq2_rGq2_1 : edgeOk2 (kσ rIq2 rGq2 wrIq2.S1) rIq2 rGq2 (pOf edgeCap rIq2 rGq2) wrIq2.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq2_rTq2_4 : edgeOk2 (kσ rIq2 rTq2 wrIq2.S4) rIq2 rTq2 (pOf edgeCap rIq2 rTq2) wrIq2.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq3_rGq3_1 : edgeOk2 (kσ rIq3 rGq3 wrIq3.S1) rIq3 rGq3 (pOf edgeCap rIq3 rGq3) wrIq3.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq3_rTq3_4 : edgeOk2 (kσ rIq3 rTq3 wrIq3.S4) rIq3 rTq3 (pOf edgeCap rIq3 rTq3) wrIq3.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq4_rGq4_1 : edgeOk2 (kσ rIq4 rGq4 wrIq4.S1) rIq4 rGq4 (pOf edgeCap rIq4 rGq4) wrIq4.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq4_rTq4_4 : edgeOk2 (kσ rIq4 rTq4 wrIq4.S4) rIq4 rTq4 (pOf edgeCap rIq4 rTq4) wrIq4.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq5_rGq5_1 : edgeOk2 (kσ rIq5 rGq5 wrIq5.S1) rIq5 rGq5 (pOf edgeCap rIq5 rGq5) wrIq5.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq5_rTq5_4 : edgeOk2 (kσ rIq5 rTq5 wrIq5.S4) rIq5 rTq5 (pOf edgeCap rIq5 rTq5) wrIq5.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq6_rGq6_1 : edgeOk2 (kσ rIq6 rGq6 wrIq6.S1) rIq6 rGq6 (pOf edgeCap rIq6 rGq6) wrIq6.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq6_rTq6_4 : edgeOk2 (kσ rIq6 rTq6 wrIq6.S4) rIq6 rTq6 (pOf edgeCap rIq6 rTq6) wrIq6.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq7_rGq7_1 : edgeOk2 (kσ rIq7 rGq7 wrIq7.S1) rIq7 rGq7 (pOf edgeCap rIq7 rGq7) wrIq7.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq7_rTq7_4 : edgeOk2 (kσ rIq7 rTq7 wrIq7.S4) rIq7 rTq7 (pOf edgeCap rIq7 rTq7) wrIq7.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq8_rGq8_1 : edgeOk2 (kσ rIq8 rGq8 wrIq8.S1) rIq8 rGq8 (pOf edgeCap rIq8 rGq8) wrIq8.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq8_rTq8_4 : edgeOk2 (kσ rIq8 rTq8 wrIq8.S4) rIq8 rTq8 (pOf edgeCap rIq8 rTq8) wrIq8.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq9_rGq9_1 : edgeOk2 (kσ rIq9 rGq9 wrIq9.S1) rIq9 rGq9 (pOf edgeCap rIq9 rGq9) wrIq9.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq9_rTq9_4 : edgeOk2 (kσ rIq9 rTq9 wrIq9.S4) rIq9 rTq9 (pOf edgeCap rIq9 rTq9) wrIq9.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq10_rGq10_1 : edgeOk2 (kσ rIq10 rGq10 wrIq10.S1) rIq10 rGq10 (pOf edgeCap rIq10 rGq10) wrIq10.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq10_rTq10_4 : edgeOk2 (kσ rIq10 rTq10 wrIq10.S4) rIq10 rTq10 (pOf edgeCap rIq10 rTq10) wrIq10.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq11_rGq11_1 : edgeOk2 (kσ rIq11 rGq11 wrIq11.S1) rIq11 rGq11 (pOf edgeCap rIq11 rGq11) wrIq11.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq11_rTq11_4 : edgeOk2 (kσ rIq11 rTq11 wrIq11.S4) rIq11 rTq11 (pOf edgeCap rIq11 rTq11) wrIq11.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq12_rGq12_1 : edgeOk2 (kσ rIq12 rGq12 wrIq12.S1) rIq12 rGq12 (pOf edgeCap rIq12 rGq12) wrIq12.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq12_rTq12_4 : edgeOk2 (kσ rIq12 rTq12 wrIq12.S4) rIq12 rTq12 (pOf edgeCap rIq12 rTq12) wrIq12.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq13_rGq13_1 : edgeOk2 (kσ rIq13 rGq13 wrIq13.S1) rIq13 rGq13 (pOf edgeCap rIq13 rGq13) wrIq13.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq13_rTq13_4 : edgeOk2 (kσ rIq13 rTq13 wrIq13.S4) rIq13 rTq13 (pOf edgeCap rIq13 rTq13) wrIq13.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq14_rGq14_1 : edgeOk2 (kσ rIq14 rGq14 wrIq14.S1) rIq14 rGq14 (pOf edgeCap rIq14 rGq14) wrIq14.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq14_rTq14_4 : edgeOk2 (kσ rIq14 rTq14 wrIq14.S4) rIq14 rTq14 (pOf edgeCap rIq14 rTq14) wrIq14.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq15_rGq15_1 : edgeOk2 (kσ rIq15 rGq15 wrIq15.S1) rIq15 rGq15 (pOf edgeCap rIq15 rGq15) wrIq15.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq15_rTq15_4 : edgeOk2 (kσ rIq15 rTq15 wrIq15.S4) rIq15 rTq15 (pOf edgeCap rIq15 rTq15) wrIq15.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq16_rGq16_1 : edgeOk2 (kσ rIq16 rGq16 wrIq16.S1) rIq16 rGq16 (pOf edgeCap rIq16 rGq16) wrIq16.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq16_rTq16_4 : edgeOk2 (kσ rIq16 rTq16 wrIq16.S4) rIq16 rTq16 (pOf edgeCap rIq16 rTq16) wrIq16.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq17_rGq17_1 : edgeOk2 (kσ rIq17 rGq17 wrIq17.S1) rIq17 rGq17 (pOf edgeCap rIq17 rGq17) wrIq17.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq17_rTq17_4 : edgeOk2 (kσ rIq17 rTq17 wrIq17.S4) rIq17 rTq17 (pOf edgeCap rIq17 rTq17) wrIq17.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq18_rGq18_1 : edgeOk2 (kσ rIq18 rGq18 wrIq18.S1) rIq18 rGq18 (pOf edgeCap rIq18 rGq18) wrIq18.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq18_rTq18_4 : edgeOk2 (kσ rIq18 rTq18 wrIq18.S4) rIq18 rTq18 (pOf edgeCap rIq18 rTq18) wrIq18.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq19_rGq19_1 : edgeOk2 (kσ rIq19 rGq19 wrIq19.S1) rIq19 rGq19 (pOf edgeCap rIq19 rGq19) wrIq19.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq19_rTq19_4 : edgeOk2 (kσ rIq19 rTq19 wrIq19.S4) rIq19 rTq19 (pOf edgeCap rIq19 rTq19) wrIq19.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq20_rGq20_1 : edgeOk2 (kσ rIq20 rGq20 wrIq20.S1) rIq20 rGq20 (pOf edgeCap rIq20 rGq20) wrIq20.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq20_rTq20_4 : edgeOk2 (kσ rIq20 rTq20 wrIq20.S4) rIq20 rTq20 (pOf edgeCap rIq20 rTq20) wrIq20.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq21_rGq21_1 : edgeOk2 (kσ rIq21 rGq21 wrIq21.S1) rIq21 rGq21 (pOf edgeCap rIq21 rGq21) wrIq21.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq21_rTq21_4 : edgeOk2 (kσ rIq21 rTq21 wrIq21.S4) rIq21 rTq21 (pOf edgeCap rIq21 rTq21) wrIq21.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq22_rGq22_1 : edgeOk2 (kσ rIq22 rGq22 wrIq22.S1) rIq22 rGq22 (pOf edgeCap rIq22 rGq22) wrIq22.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq22_rTq22_4 : edgeOk2 (kσ rIq22 rTq22 wrIq22.S4) rIq22 rTq22 (pOf edgeCap rIq22 rTq22) wrIq22.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq23_rGq23_1 : edgeOk2 (kσ rIq23 rGq23 wrIq23.S1) rIq23 rGq23 (pOf edgeCap rIq23 rGq23) wrIq23.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq23_rTq23_4 : edgeOk2 (kσ rIq23 rTq23 wrIq23.S4) rIq23 rTq23 (pOf edgeCap rIq23 rTq23) wrIq23.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq24_rGq24_1 : edgeOk2 (kσ rIq24 rGq24 wrIq24.S1) rIq24 rGq24 (pOf edgeCap rIq24 rGq24) wrIq24.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq24_rTq24_4 : edgeOk2 (kσ rIq24 rTq24 wrIq24.S4) rIq24 rTq24 (pOf edgeCap rIq24 rTq24) wrIq24.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq25_rGq25_1 : edgeOk2 (kσ rIq25 rGq25 wrIq25.S1) rIq25 rGq25 (pOf edgeCap rIq25 rGq25) wrIq25.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq25_rTq25_4 : edgeOk2 (kσ rIq25 rTq25 wrIq25.S4) rIq25 rTq25 (pOf edgeCap rIq25 rTq25) wrIq25.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq26_rGq26_1 : edgeOk2 (kσ rIq26 rGq26 wrIq26.S1) rIq26 rGq26 (pOf edgeCap rIq26 rGq26) wrIq26.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq26_rTq26_4 : edgeOk2 (kσ rIq26 rTq26 wrIq26.S4) rIq26 rTq26 (pOf edgeCap rIq26 rTq26) wrIq26.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq27_rGq27_1 : edgeOk2 (kσ rIq27 rGq27 wrIq27.S1) rIq27 rGq27 (pOf edgeCap rIq27 rGq27) wrIq27.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq27_rTq27_4 : edgeOk2 (kσ rIq27 rTq27 wrIq27.S4) rIq27 rTq27 (pOf edgeCap rIq27 rTq27) wrIq27.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq28_rGq28_1 : edgeOk2 (kσ rIq28 rGq28 wrIq28.S1) rIq28 rGq28 (pOf edgeCap rIq28 rGq28) wrIq28.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq28_rTq28_4 : edgeOk2 (kσ rIq28 rTq28 wrIq28.S4) rIq28 rTq28 (pOf edgeCap rIq28 rTq28) wrIq28.S4 dirtyAll = true := by
  decide +kernel
theorem edge_rIq29_rGq29_1 : edgeOk2 (kσ rIq29 rGq29 wrIq29.S1) rIq29 rGq29 (pOf edgeCap rIq29 rGq29) wrIq29.S1 dirtyAll = true := by
  decide +kernel
theorem edge_rIq29_rTq29_4 : edgeOk2 (kσ rIq29 rTq29 wrIq29.S4) rIq29 rTq29 (pOf edgeCap rIq29 rTq29) wrIq29.S4 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
