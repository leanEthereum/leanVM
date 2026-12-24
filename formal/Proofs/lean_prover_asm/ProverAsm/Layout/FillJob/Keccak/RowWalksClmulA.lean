module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[0]` to `r[9]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 0 to 9.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrTq0 := run code jt cuts rTq0.i (withCl rTq0.S)
sym_walk wrRq0 := run code jt cuts rRq0.i (withCl rRq0.S)
sym_walk wrTq1 := run code jt cuts rTq1.i (withCl rTq1.S)
sym_walk wrRq1 := run code jt cuts rRq1.i (withCl rRq1.S)
sym_walk wrTq2 := run code jt cuts rTq2.i (withCl rTq2.S)
sym_walk wrRq2 := run code jt cuts rRq2.i (withCl rRq2.S)
sym_walk wrTq3 := run code jt cuts rTq3.i (withCl rTq3.S)
sym_walk wrRq3 := run code jt cuts rRq3.i (withCl rRq3.S)
sym_walk wrTq4 := run code jt cuts rTq4.i (withCl rTq4.S)
sym_walk wrRq4 := run code jt cuts rRq4.i (withCl rRq4.S)
sym_walk wrTq5 := run code jt cuts rTq5.i (withCl rTq5.S)
sym_walk wrRq5 := run code jt cuts rRq5.i (withCl rRq5.S)
sym_walk wrTq6 := run code jt cuts rTq6.i (withCl rTq6.S)
sym_walk wrRq6 := run code jt cuts rRq6.i (withCl rRq6.S)
sym_walk wrTq7 := run code jt cuts rTq7.i (withCl rTq7.S)
sym_walk wrRq7 := run code jt cuts rRq7.i (withCl rRq7.S)
sym_walk wrTq8 := run code jt cuts rTq8.i (withCl rTq8.S)
sym_walk wrRq8 := run code jt cuts rRq8.i (withCl rRq8.S)
sym_walk wrTq9 := run code jt cuts rTq9.i (withCl rTq9.S)
sym_walk wrRq9 := run code jt cuts rRq9.i (withCl rRq9.S)

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rTq0_rRq0_0 : edgeOk2 (kσ rTq0 rRq0 wrTq0.S0) rTq0 rRq0 (pOf edgeCap rTq0 rRq0) wrTq0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq0_rGq1_0 : edgeOk2 (kσ rRq0 rGq1 wrRq0.S0) rRq0 rGq1 (pOf edgeCap rRq0 rGq1) wrRq0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq0_rGq1_3 : edgeOk2 (kσ rRq0 rGq1 wrRq0.S3) rRq0 rGq1 (pOf edgeCap rRq0 rGq1) wrRq0.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq0_rTq1_6 : edgeOk2 (kσ rRq0 rTq1 wrRq0.S6) rRq0 rTq1 (pOf edgeCap rRq0 rTq1) wrRq0.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq1_rRq1_0 : edgeOk2 (kσ rTq1 rRq1 wrTq1.S0) rTq1 rRq1 (pOf edgeCap rTq1 rRq1) wrTq1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq1_rGq2_0 : edgeOk2 (kσ rRq1 rGq2 wrRq1.S0) rRq1 rGq2 (pOf edgeCap rRq1 rGq2) wrRq1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq1_rGq2_3 : edgeOk2 (kσ rRq1 rGq2 wrRq1.S3) rRq1 rGq2 (pOf edgeCap rRq1 rGq2) wrRq1.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq1_rTq2_6 : edgeOk2 (kσ rRq1 rTq2 wrRq1.S6) rRq1 rTq2 (pOf edgeCap rRq1 rTq2) wrRq1.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq2_rRq2_0 : edgeOk2 (kσ rTq2 rRq2 wrTq2.S0) rTq2 rRq2 (pOf edgeCap rTq2 rRq2) wrTq2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq2_rGq3_0 : edgeOk2 (kσ rRq2 rGq3 wrRq2.S0) rRq2 rGq3 (pOf edgeCap rRq2 rGq3) wrRq2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq2_rGq3_3 : edgeOk2 (kσ rRq2 rGq3 wrRq2.S3) rRq2 rGq3 (pOf edgeCap rRq2 rGq3) wrRq2.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq2_rTq3_6 : edgeOk2 (kσ rRq2 rTq3 wrRq2.S6) rRq2 rTq3 (pOf edgeCap rRq2 rTq3) wrRq2.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq3_rRq3_0 : edgeOk2 (kσ rTq3 rRq3 wrTq3.S0) rTq3 rRq3 (pOf edgeCap rTq3 rRq3) wrTq3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq3_rGq4_0 : edgeOk2 (kσ rRq3 rGq4 wrRq3.S0) rRq3 rGq4 (pOf edgeCap rRq3 rGq4) wrRq3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq3_rGq4_3 : edgeOk2 (kσ rRq3 rGq4 wrRq3.S3) rRq3 rGq4 (pOf edgeCap rRq3 rGq4) wrRq3.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq3_rTq4_6 : edgeOk2 (kσ rRq3 rTq4 wrRq3.S6) rRq3 rTq4 (pOf edgeCap rRq3 rTq4) wrRq3.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq4_rRq4_0 : edgeOk2 (kσ rTq4 rRq4 wrTq4.S0) rTq4 rRq4 (pOf edgeCap rTq4 rRq4) wrTq4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq4_rGq5_0 : edgeOk2 (kσ rRq4 rGq5 wrRq4.S0) rRq4 rGq5 (pOf edgeCap rRq4 rGq5) wrRq4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq4_rGq5_3 : edgeOk2 (kσ rRq4 rGq5 wrRq4.S3) rRq4 rGq5 (pOf edgeCap rRq4 rGq5) wrRq4.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq4_rTq5_6 : edgeOk2 (kσ rRq4 rTq5 wrRq4.S6) rRq4 rTq5 (pOf edgeCap rRq4 rTq5) wrRq4.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq5_rRq5_0 : edgeOk2 (kσ rTq5 rRq5 wrTq5.S0) rTq5 rRq5 (pOf edgeCap rTq5 rRq5) wrTq5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq5_rGq6_0 : edgeOk2 (kσ rRq5 rGq6 wrRq5.S0) rRq5 rGq6 (pOf edgeCap rRq5 rGq6) wrRq5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq5_rGq6_3 : edgeOk2 (kσ rRq5 rGq6 wrRq5.S3) rRq5 rGq6 (pOf edgeCap rRq5 rGq6) wrRq5.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq5_rTq6_6 : edgeOk2 (kσ rRq5 rTq6 wrRq5.S6) rRq5 rTq6 (pOf edgeCap rRq5 rTq6) wrRq5.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq6_rRq6_0 : edgeOk2 (kσ rTq6 rRq6 wrTq6.S0) rTq6 rRq6 (pOf edgeCap rTq6 rRq6) wrTq6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq6_rGq7_0 : edgeOk2 (kσ rRq6 rGq7 wrRq6.S0) rRq6 rGq7 (pOf edgeCap rRq6 rGq7) wrRq6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq6_rGq7_3 : edgeOk2 (kσ rRq6 rGq7 wrRq6.S3) rRq6 rGq7 (pOf edgeCap rRq6 rGq7) wrRq6.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq6_rTq7_6 : edgeOk2 (kσ rRq6 rTq7 wrRq6.S6) rRq6 rTq7 (pOf edgeCap rRq6 rTq7) wrRq6.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq7_rRq7_0 : edgeOk2 (kσ rTq7 rRq7 wrTq7.S0) rTq7 rRq7 (pOf edgeCap rTq7 rRq7) wrTq7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq7_rGq8_0 : edgeOk2 (kσ rRq7 rGq8 wrRq7.S0) rRq7 rGq8 (pOf edgeCap rRq7 rGq8) wrRq7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq7_rGq8_3 : edgeOk2 (kσ rRq7 rGq8 wrRq7.S3) rRq7 rGq8 (pOf edgeCap rRq7 rGq8) wrRq7.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq7_rTq8_6 : edgeOk2 (kσ rRq7 rTq8 wrRq7.S6) rRq7 rTq8 (pOf edgeCap rRq7 rTq8) wrRq7.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq8_rRq8_0 : edgeOk2 (kσ rTq8 rRq8 wrTq8.S0) rTq8 rRq8 (pOf edgeCap rTq8 rRq8) wrTq8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq8_rGq9_0 : edgeOk2 (kσ rRq8 rGq9 wrRq8.S0) rRq8 rGq9 (pOf edgeCap rRq8 rGq9) wrRq8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq8_rGq9_3 : edgeOk2 (kσ rRq8 rGq9 wrRq8.S3) rRq8 rGq9 (pOf edgeCap rRq8 rGq9) wrRq8.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq8_rTq9_6 : edgeOk2 (kσ rRq8 rTq9 wrRq8.S6) rRq8 rTq9 (pOf edgeCap rRq8 rTq9) wrRq8.S6 dirtyAll = true := by
  decide +kernel
theorem edge_rTq9_rRq9_0 : edgeOk2 (kσ rTq9 rRq9 wrTq9.S0) rTq9 rRq9 (pOf edgeCap rTq9 rRq9) wrTq9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq9_rGq10_0 : edgeOk2 (kσ rRq9 rGq10 wrRq9.S0) rRq9 rGq10 (pOf edgeCap rRq9 rGq10) wrRq9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rRq9_rGq10_3 : edgeOk2 (kσ rRq9 rGq10 wrRq9.S3) rRq9 rGq10 (pOf edgeCap rRq9 rGq10) wrRq9.S3 dirtyAll = true := by
  decide +kernel
theorem edge_rRq9_rTq10_6 : edgeOk2 (kσ rRq9 rTq10 wrRq9.S6) rRq9 rTq10 (pOf edgeCap rRq9 rTq10) wrRq9.S6 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
