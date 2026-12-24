module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[10]` to `r[19]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 10 to 19.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrTq10 := run code jt cuts rTq10.i (withCl rTq10.S)
sym_walk wrRq10 := run code jt cuts rRq10.i (withCl rRq10.S)
sym_walk wrTq11 := run code jt cuts rTq11.i (withCl rTq11.S)
sym_walk wrRq11 := run code jt cuts rRq11.i (withCl rRq11.S)
sym_walk wrTq12 := run code jt cuts rTq12.i (withCl rTq12.S)
sym_walk wrRq12 := run code jt cuts rRq12.i (withCl rRq12.S)
sym_walk wrTq13 := run code jt cuts rTq13.i (withCl rTq13.S)
sym_walk wrRq13 := run code jt cuts rRq13.i (withCl rRq13.S)
sym_walk wrTq14 := run code jt cuts rTq14.i (withCl rTq14.S)
sym_walk wrRq14 := run code jt cuts rRq14.i (withCl rRq14.S)
sym_walk wrTq15 := run code jt cuts rTq15.i (withCl rTq15.S)
sym_walk wrRq15 := run code jt cuts rRq15.i (withCl rRq15.S)
sym_walk wrTq16 := run code jt cuts rTq16.i (withCl rTq16.S)
sym_walk wrRq16 := run code jt cuts rRq16.i (withCl rRq16.S)
sym_walk wrTq17 := run code jt cuts rTq17.i (withCl rTq17.S)
sym_walk wrRq17 := run code jt cuts rRq17.i (withCl rRq17.S)
sym_walk wrTq18 := run code jt cuts rTq18.i (withCl rTq18.S)
sym_walk wrRq18 := run code jt cuts rRq18.i (withCl rRq18.S)
sym_walk wrTq19 := run code jt cuts rTq19.i (withCl rTq19.S)
sym_walk wrRq19 := run code jt cuts rRq19.i (withCl rRq19.S)

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rTq10_rRq10_0 : edgeOk2 (kσ rTq10 rRq10 wrTq10.S0) rTq10 rRq10 (pOf edgeCap rTq10 rRq10) wrTq10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq10_rGq11_0 : edgeOk2 (kσ rRq10 rGq11 wrRq10.S0) rRq10 rGq11 (pOf edgeCap rRq10 rGq11) wrRq10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq10_rGq11_3 : edgeOk2 (kσ rRq10 rGq11 wrRq10.S3) rRq10 rGq11 (pOf edgeCap rRq10 rGq11) wrRq10.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq10_rTq11_6 : edgeOk2 (kσ rRq10 rTq11 wrRq10.S6) rRq10 rTq11 (pOf edgeCap rRq10 rTq11) wrRq10.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq11_rRq11_0 : edgeOk2 (kσ rTq11 rRq11 wrTq11.S0) rTq11 rRq11 (pOf edgeCap rTq11 rRq11) wrTq11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq11_rGq12_0 : edgeOk2 (kσ rRq11 rGq12 wrRq11.S0) rRq11 rGq12 (pOf edgeCap rRq11 rGq12) wrRq11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq11_rGq12_3 : edgeOk2 (kσ rRq11 rGq12 wrRq11.S3) rRq11 rGq12 (pOf edgeCap rRq11 rGq12) wrRq11.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq11_rTq12_6 : edgeOk2 (kσ rRq11 rTq12 wrRq11.S6) rRq11 rTq12 (pOf edgeCap rRq11 rTq12) wrRq11.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq12_rRq12_0 : edgeOk2 (kσ rTq12 rRq12 wrTq12.S0) rTq12 rRq12 (pOf edgeCap rTq12 rRq12) wrTq12.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq12_rGq13_0 : edgeOk2 (kσ rRq12 rGq13 wrRq12.S0) rRq12 rGq13 (pOf edgeCap rRq12 rGq13) wrRq12.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq12_rGq13_3 : edgeOk2 (kσ rRq12 rGq13 wrRq12.S3) rRq12 rGq13 (pOf edgeCap rRq12 rGq13) wrRq12.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq12_rTq13_6 : edgeOk2 (kσ rRq12 rTq13 wrRq12.S6) rRq12 rTq13 (pOf edgeCap rRq12 rTq13) wrRq12.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq13_rRq13_0 : edgeOk2 (kσ rTq13 rRq13 wrTq13.S0) rTq13 rRq13 (pOf edgeCap rTq13 rRq13) wrTq13.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq13_rGq14_0 : edgeOk2 (kσ rRq13 rGq14 wrRq13.S0) rRq13 rGq14 (pOf edgeCap rRq13 rGq14) wrRq13.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq13_rGq14_3 : edgeOk2 (kσ rRq13 rGq14 wrRq13.S3) rRq13 rGq14 (pOf edgeCap rRq13 rGq14) wrRq13.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq13_rTq14_6 : edgeOk2 (kσ rRq13 rTq14 wrRq13.S6) rRq13 rTq14 (pOf edgeCap rRq13 rTq14) wrRq13.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq14_rRq14_0 : edgeOk2 (kσ rTq14 rRq14 wrTq14.S0) rTq14 rRq14 (pOf edgeCap rTq14 rRq14) wrTq14.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq14_rGq15_0 : edgeOk2 (kσ rRq14 rGq15 wrRq14.S0) rRq14 rGq15 (pOf edgeCap rRq14 rGq15) wrRq14.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq14_rGq15_3 : edgeOk2 (kσ rRq14 rGq15 wrRq14.S3) rRq14 rGq15 (pOf edgeCap rRq14 rGq15) wrRq14.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq14_rTq15_6 : edgeOk2 (kσ rRq14 rTq15 wrRq14.S6) rRq14 rTq15 (pOf edgeCap rRq14 rTq15) wrRq14.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq15_rRq15_0 : edgeOk2 (kσ rTq15 rRq15 wrTq15.S0) rTq15 rRq15 (pOf edgeCap rTq15 rRq15) wrTq15.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq15_rGq16_0 : edgeOk2 (kσ rRq15 rGq16 wrRq15.S0) rRq15 rGq16 (pOf edgeCap rRq15 rGq16) wrRq15.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq15_rGq16_3 : edgeOk2 (kσ rRq15 rGq16 wrRq15.S3) rRq15 rGq16 (pOf edgeCap rRq15 rGq16) wrRq15.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq15_rTq16_6 : edgeOk2 (kσ rRq15 rTq16 wrRq15.S6) rRq15 rTq16 (pOf edgeCap rRq15 rTq16) wrRq15.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq16_rRq16_0 : edgeOk2 (kσ rTq16 rRq16 wrTq16.S0) rTq16 rRq16 (pOf edgeCap rTq16 rRq16) wrTq16.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq16_rGq17_0 : edgeOk2 (kσ rRq16 rGq17 wrRq16.S0) rRq16 rGq17 (pOf edgeCap rRq16 rGq17) wrRq16.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq16_rGq17_3 : edgeOk2 (kσ rRq16 rGq17 wrRq16.S3) rRq16 rGq17 (pOf edgeCap rRq16 rGq17) wrRq16.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq16_rTq17_6 : edgeOk2 (kσ rRq16 rTq17 wrRq16.S6) rRq16 rTq17 (pOf edgeCap rRq16 rTq17) wrRq16.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq17_rRq17_0 : edgeOk2 (kσ rTq17 rRq17 wrTq17.S0) rTq17 rRq17 (pOf edgeCap rTq17 rRq17) wrTq17.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq17_rGq18_0 : edgeOk2 (kσ rRq17 rGq18 wrRq17.S0) rRq17 rGq18 (pOf edgeCap rRq17 rGq18) wrRq17.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq17_rGq18_3 : edgeOk2 (kσ rRq17 rGq18 wrRq17.S3) rRq17 rGq18 (pOf edgeCap rRq17 rGq18) wrRq17.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq17_rTq18_6 : edgeOk2 (kσ rRq17 rTq18 wrRq17.S6) rRq17 rTq18 (pOf edgeCap rRq17 rTq18) wrRq17.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq18_rRq18_0 : edgeOk2 (kσ rTq18 rRq18 wrTq18.S0) rTq18 rRq18 (pOf edgeCap rTq18 rRq18) wrTq18.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq18_rGq19_0 : edgeOk2 (kσ rRq18 rGq19 wrRq18.S0) rRq18 rGq19 (pOf edgeCap rRq18 rGq19) wrRq18.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq18_rGq19_3 : edgeOk2 (kσ rRq18 rGq19 wrRq18.S3) rRq18 rGq19 (pOf edgeCap rRq18 rGq19) wrRq18.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq18_rTq19_6 : edgeOk2 (kσ rRq18 rTq19 wrRq18.S6) rRq18 rTq19 (pOf edgeCap rRq18 rTq19) wrRq18.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq19_rRq19_0 : edgeOk2 (kσ rTq19 rRq19 wrTq19.S0) rTq19 rRq19 (pOf edgeCap rTq19 rRq19) wrTq19.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq19_rGq20_0 : edgeOk2 (kσ rRq19 rGq20 wrRq19.S0) rRq19 rGq20 (pOf edgeCap rRq19 rGq20) wrRq19.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq19_rGq20_3 : edgeOk2 (kσ rRq19 rGq20 wrRq19.S3) rRq19 rGq20 (pOf edgeCap rRq19 rGq20) wrRq19.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq19_rTq20_6 : edgeOk2 (kσ rRq19 rTq20 wrRq19.S6) rRq19 rTq20 (pOf edgeCap rRq19 rTq20) wrRq19.S6 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
