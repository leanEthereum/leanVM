module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the column stores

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

sym_walk wrC3 := run code jt cuts rC3.i rC3.S
sym_walk wrS0 := run code jt cuts rS0.i rS0.S
sym_walk wrS1 := run code jt cuts rS1.i rS1.S
sym_walk wrS2 := run code jt cuts rS2.i rS2.S
sym_walk wrS3 := run code jt cuts rS3.i rS3.S
sym_walk wrS4 := run code jt cuts rS4.i rS4.S
sym_walk wrS5 := run code jt cuts rS5.i rS5.S
sym_walk wrS6 := run code jt cuts rS6.i rS6.S
sym_walk wrS7 := run code jt cuts rS7.i rS7.S
sym_walk wrS8 := run code jt cuts rS8.i rS8.S
sym_walk wrS9 := run code jt cuts rS9.i rS9.S
sym_walk wrS10 := run code jt cuts rS10.i rS10.S
sym_walk wrS11 := run code jt cuts rS11.i rS11.S
sym_walk wrS12 := run code jt cuts rS12.i rS12.S
sym_walk wrS13 := run code jt cuts rS13.i rS13.S
sym_walk wrS14 := run code jt cuts rS14.i rS14.S
sym_walk wrS15 := run code jt cuts rS15.i rS15.S
sym_walk wrS16 := run code jt cuts rS16.i rS16.S
sym_walk wrS17 := run code jt cuts rS17.i rS17.S
sym_walk wrS18 := run code jt cuts rS18.i rS18.S
sym_walk wrS19 := run code jt cuts rS19.i rS19.S
sym_walk wrS20 := run code jt cuts rS20.i rS20.S
sym_walk wrS21 := run code jt cuts rS21.i rS21.S
sym_walk wrS22 := run code jt cuts rS22.i rS22.S
sym_walk wrS23 := run code jt cuts rS23.i rS23.S
sym_walk wrS24 := run code jt cuts rS24.i rS24.S
sym_walk wrS25 := run code jt cuts rS25.i rS25.S
sym_walk wrS26 := run code jt cuts rS26.i rS26.S
sym_walk wrS27 := run code jt cuts rS27.i rS27.S
sym_walk wrS28 := run code jt cuts rS28.i rS28.S
sym_walk wrS29 := run code jt cuts rS29.i rS29.S
sym_walk wrS30 := run code jt cuts rS30.i rS30.S
sym_walk wrS31 := run code jt cuts rS31.i rS31.S
sym_walk wrS32 := run code jt cuts rS32.i rS32.S
sym_walk wrS33 := run code jt cuts rS33.i rS33.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rC3_rS0_0 : edgeOk2 (kσ rC3 rS0 wrC3.S0) rC3 rS0 (pOf edgeCap rC3 rS0) wrC3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS0_rS1_0 : edgeOk2 (kσ rS0 rS1 wrS0.S0) rS0 rS1 (pOf edgeCap rS0 rS1) wrS0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS1_rS2_0 : edgeOk2 (kσ rS1 rS2 wrS1.S0) rS1 rS2 (pOf edgeCap rS1 rS2) wrS1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS2_rS3_0 : edgeOk2 (kσ rS2 rS3 wrS2.S0) rS2 rS3 (pOf edgeCap rS2 rS3) wrS2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS3_rS4_0 : edgeOk2 (kσ rS3 rS4 wrS3.S0) rS3 rS4 (pOf edgeCap rS3 rS4) wrS3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS4_rS5_0 : edgeOk2 (kσ rS4 rS5 wrS4.S0) rS4 rS5 (pOf edgeCap rS4 rS5) wrS4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS5_rS6_0 : edgeOk2 (kσ rS5 rS6 wrS5.S0) rS5 rS6 (pOf edgeCap rS5 rS6) wrS5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS6_rS7_0 : edgeOk2 (kσ rS6 rS7 wrS6.S0) rS6 rS7 (pOf edgeCap rS6 rS7) wrS6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS7_rS8_0 : edgeOk2 (kσ rS7 rS8 wrS7.S0) rS7 rS8 (pOf edgeCap rS7 rS8) wrS7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS8_rS9_0 : edgeOk2 (kσ rS8 rS9 wrS8.S0) rS8 rS9 (pOf edgeCap rS8 rS9) wrS8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS9_rS10_0 : edgeOk2 (kσ rS9 rS10 wrS9.S0) rS9 rS10 (pOf edgeCap rS9 rS10) wrS9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS10_rS11_0 : edgeOk2 (kσ rS10 rS11 wrS10.S0) rS10 rS11 (pOf edgeCap rS10 rS11) wrS10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS11_rS12_0 : edgeOk2 (kσ rS11 rS12 wrS11.S0) rS11 rS12 (pOf edgeCap rS11 rS12) wrS11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS12_rS13_0 : edgeOk2 (kσ rS12 rS13 wrS12.S0) rS12 rS13 (pOf edgeCap rS12 rS13) wrS12.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS13_rS14_0 : edgeOk2 (kσ rS13 rS14 wrS13.S0) rS13 rS14 (pOf edgeCap rS13 rS14) wrS13.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS14_rS15_0 : edgeOk2 (kσ rS14 rS15 wrS14.S0) rS14 rS15 (pOf edgeCap rS14 rS15) wrS14.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS15_rS16_0 : edgeOk2 (kσ rS15 rS16 wrS15.S0) rS15 rS16 (pOf edgeCap rS15 rS16) wrS15.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS16_rS17_0 : edgeOk2 (kσ rS16 rS17 wrS16.S0) rS16 rS17 (pOf edgeCap rS16 rS17) wrS16.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS17_rS18_0 : edgeOk2 (kσ rS17 rS18 wrS17.S0) rS17 rS18 (pOf edgeCap rS17 rS18) wrS17.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS18_rS19_0 : edgeOk2 (kσ rS18 rS19 wrS18.S0) rS18 rS19 (pOf edgeCap rS18 rS19) wrS18.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS19_rS20_0 : edgeOk2 (kσ rS19 rS20 wrS19.S0) rS19 rS20 (pOf edgeCap rS19 rS20) wrS19.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS20_rS21_0 : edgeOk2 (kσ rS20 rS21 wrS20.S0) rS20 rS21 (pOf edgeCap rS20 rS21) wrS20.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS21_rS22_0 : edgeOk2 (kσ rS21 rS22 wrS21.S0) rS21 rS22 (pOf edgeCap rS21 rS22) wrS21.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS22_rS23_0 : edgeOk2 (kσ rS22 rS23 wrS22.S0) rS22 rS23 (pOf edgeCap rS22 rS23) wrS22.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS23_rS24_0 : edgeOk2 (kσ rS23 rS24 wrS23.S0) rS23 rS24 (pOf edgeCap rS23 rS24) wrS23.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS24_rS25_0 : edgeOk2 (kσ rS24 rS25 wrS24.S0) rS24 rS25 (pOf edgeCap rS24 rS25) wrS24.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS25_rS26_0 : edgeOk2 (kσ rS25 rS26 wrS25.S0) rS25 rS26 (pOf edgeCap rS25 rS26) wrS25.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS26_rS27_0 : edgeOk2 (kσ rS26 rS27 wrS26.S0) rS26 rS27 (pOf edgeCap rS26 rS27) wrS26.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS27_rS28_0 : edgeOk2 (kσ rS27 rS28 wrS27.S0) rS27 rS28 (pOf edgeCap rS27 rS28) wrS27.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS28_rS29_0 : edgeOk2 (kσ rS28 rS29 wrS28.S0) rS28 rS29 (pOf edgeCap rS28 rS29) wrS28.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS29_rS30_0 : edgeOk2 (kσ rS29 rS30 wrS29.S0) rS29 rS30 (pOf edgeCap rS29 rS30) wrS29.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS30_rS31_0 : edgeOk2 (kσ rS30 rS31 wrS30.S0) rS30 rS31 (pOf edgeCap rS30 rS31) wrS30.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS31_rS32_0 : edgeOk2 (kσ rS31 rS32 wrS31.S0) rS31 rS32 (pOf edgeCap rS31 rS32) wrS31.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS32_rS33_0 : edgeOk2 (kσ rS32 rS33 wrS32.S0) rS32 rS33 (pOf edgeCap rS32 rS33) wrS32.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS33_cW_0 : edgeOk2 (kσ rS33 cW wrS33.S0) rS33 cW (pOf edgeCap rS33 cW) wrS33.S0 dirtyAll = true := by
  decide +kernel
theorem edge_rS33_cE_1 : edgeOk2 (kσ rS33 cE wrS33.S1) rS33 cE (pOf edgeCap rS33 cE) wrS33.S1 dirtyAll = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
