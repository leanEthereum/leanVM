module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks between its cuts (`Layout.FillJob.Keccak.BlockCuts`)

One walk from each cut before the rows' (`Keccak.RowWalks*`) but `cP`, the 4-way Keccak-f loop's head, which
`Keccak.loop_ok.permute_spec` runs, and `cG 32` and `cGr 8`, which no run reaches: `cL 31`'s leaf back to the
gather's head needs R9, `10000(%rsp)` after row 31, to differ from the rows' end `3600 + 200 n` (ghost 1125, `n ≤ 32`
the block's rows), and `cA 7`'s to the groups' head a ninth group of four states. Each ends at cuts, at the calls of `memset`, `memcpy` (through the GOT) and
`keccak_f`, or at the calls of `panic_bounds_check` (a lane's index out of the input lanes).

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wM0 := run code jt cuts cM0.i cM0.S
sym_walk wG0 := run code jt cuts (cG 0).i (cG 0).S
sym_walk wG1 := run code jt cuts (cG 1).i (cG 1).S
sym_walk wG2 := run code jt cuts (cG 2).i (cG 2).S
sym_walk wG3 := run code jt cuts (cG 3).i (cG 3).S
sym_walk wG4 := run code jt cuts (cG 4).i (cG 4).S
sym_walk wG5 := run code jt cuts (cG 5).i (cG 5).S
sym_walk wG6 := run code jt cuts (cG 6).i (cG 6).S
sym_walk wG7 := run code jt cuts (cG 7).i (cG 7).S
sym_walk wG8 := run code jt cuts (cG 8).i (cG 8).S
sym_walk wG9 := run code jt cuts (cG 9).i (cG 9).S
sym_walk wG10 := run code jt cuts (cG 10).i (cG 10).S
sym_walk wG11 := run code jt cuts (cG 11).i (cG 11).S
sym_walk wG12 := run code jt cuts (cG 12).i (cG 12).S
sym_walk wG13 := run code jt cuts (cG 13).i (cG 13).S
sym_walk wG14 := run code jt cuts (cG 14).i (cG 14).S
sym_walk wG15 := run code jt cuts (cG 15).i (cG 15).S
sym_walk wG16 := run code jt cuts (cG 16).i (cG 16).S
sym_walk wG17 := run code jt cuts (cG 17).i (cG 17).S
sym_walk wG18 := run code jt cuts (cG 18).i (cG 18).S
sym_walk wG19 := run code jt cuts (cG 19).i (cG 19).S
sym_walk wG20 := run code jt cuts (cG 20).i (cG 20).S
sym_walk wG21 := run code jt cuts (cG 21).i (cG 21).S
sym_walk wG22 := run code jt cuts (cG 22).i (cG 22).S
sym_walk wG23 := run code jt cuts (cG 23).i (cG 23).S
sym_walk wG24 := run code jt cuts (cG 24).i (cG 24).S
sym_walk wG25 := run code jt cuts (cG 25).i (cG 25).S
sym_walk wG26 := run code jt cuts (cG 26).i (cG 26).S
sym_walk wG27 := run code jt cuts (cG 27).i (cG 27).S
sym_walk wG28 := run code jt cuts (cG 28).i (cG 28).S
sym_walk wG29 := run code jt cuts (cG 29).i (cG 29).S
sym_walk wG30 := run code jt cuts (cG 30).i (cG 30).S
sym_walk wG31 := run code jt cuts (cG 31).i (cG 31).S
sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S
sym_walk wL8 := run code jt cuts (cL 8).i (cL 8).S
sym_walk wL9 := run code jt cuts (cL 9).i (cL 9).S
sym_walk wL10 := run code jt cuts (cL 10).i (cL 10).S
sym_walk wL11 := run code jt cuts (cL 11).i (cL 11).S
sym_walk wL12 := run code jt cuts (cL 12).i (cL 12).S
sym_walk wL13 := run code jt cuts (cL 13).i (cL 13).S
sym_walk wL14 := run code jt cuts (cL 14).i (cL 14).S
sym_walk wL15 := run code jt cuts (cL 15).i (cL 15).S
sym_walk wL16 := run code jt cuts (cL 16).i (cL 16).S
sym_walk wL17 := run code jt cuts (cL 17).i (cL 17).S
sym_walk wL18 := run code jt cuts (cL 18).i (cL 18).S
sym_walk wL19 := run code jt cuts (cL 19).i (cL 19).S
sym_walk wL20 := run code jt cuts (cL 20).i (cL 20).S
sym_walk wL21 := run code jt cuts (cL 21).i (cL 21).S
sym_walk wL22 := run code jt cuts (cL 22).i (cL 22).S
sym_walk wL23 := run code jt cuts (cL 23).i (cL 23).S
sym_walk wL24 := run code jt cuts (cL 24).i (cL 24).S
sym_walk wL25 := run code jt cuts (cL 25).i (cL 25).S
sym_walk wL26 := run code jt cuts (cL 26).i (cL 26).S
sym_walk wL27 := run code jt cuts (cL 27).i (cL 27).S
sym_walk wL28 := run code jt cuts (cL 28).i (cL 28).S
sym_walk wL29 := run code jt cuts (cL 29).i (cL 29).S
sym_walk wL30 := run code jt cuts (cL 30).i (cL 30).S
sym_walk wL31 := run code jt cuts (cL 31).i (cL 31).S
sym_walk wC1 := run code jt cuts cC1.i cC1.S
sym_walk wGr0 := run code jt cuts (cGr 0).i (cGr 0).S
sym_walk wM1_0 := run code jt cuts (cM1 0).i (cM1 0).S
sym_walk wA0 := run code jt cuts (cA 0).i (cA 0).S
sym_walk wGr1 := run code jt cuts (cGr 1).i (cGr 1).S
sym_walk wM1_1 := run code jt cuts (cM1 1).i (cM1 1).S
sym_walk wA1 := run code jt cuts (cA 1).i (cA 1).S
sym_walk wGr2 := run code jt cuts (cGr 2).i (cGr 2).S
sym_walk wM1_2 := run code jt cuts (cM1 2).i (cM1 2).S
sym_walk wA2 := run code jt cuts (cA 2).i (cA 2).S
sym_walk wGr3 := run code jt cuts (cGr 3).i (cGr 3).S
sym_walk wM1_3 := run code jt cuts (cM1 3).i (cM1 3).S
sym_walk wA3 := run code jt cuts (cA 3).i (cA 3).S
sym_walk wGr4 := run code jt cuts (cGr 4).i (cGr 4).S
sym_walk wM1_4 := run code jt cuts (cM1 4).i (cM1 4).S
sym_walk wA4 := run code jt cuts (cA 4).i (cA 4).S
sym_walk wGr5 := run code jt cuts (cGr 5).i (cGr 5).S
sym_walk wM1_5 := run code jt cuts (cM1 5).i (cM1 5).S
sym_walk wA5 := run code jt cuts (cA 5).i (cA 5).S
sym_walk wGr6 := run code jt cuts (cGr 6).i (cGr 6).S
sym_walk wM1_6 := run code jt cuts (cM1 6).i (cM1 6).S
sym_walk wA6 := run code jt cuts (cA 6).i (cA 6).S
sym_walk wGr7 := run code jt cuts (cGr 7).i (cGr 7).S
sym_walk wM1_7 := run code jt cuts (cM1 7).i (cM1 7).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wKr := run code jt cuts cKr.i cKr.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_c0_cE_0 : edgeOk2 (kσ c0 cE w0.S0) c0 cE (pOf edgeCap c0 cE) w0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM0_cE_0 : edgeOk2 (kσ cM0 cE wM0.S0) cM0 cE (pOf edgeCap cM0 cE) wM0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM0_cG0_1 : edgeOk2 (kσ cM0 (cG 0) wM0.S1) cM0 (cG 0) (pOf edgeCap cM0 (cG 0)) wM0.S1 dirtyAll = true := by
  decide +kernel
theorem edge_cL0_cG1_0 : edgeOk2 (kσ (cL 0) (cG 1) wL0.S0) (cL 0) (cG 1) (pOf edgeCap (cL 0) (cG 1)) wL0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL1_cG2_0 : edgeOk2 (kσ (cL 1) (cG 2) wL1.S0) (cL 1) (cG 2) (pOf edgeCap (cL 1) (cG 2)) wL1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL2_cG3_0 : edgeOk2 (kσ (cL 2) (cG 3) wL2.S0) (cL 2) (cG 3) (pOf edgeCap (cL 2) (cG 3)) wL2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL3_cG4_0 : edgeOk2 (kσ (cL 3) (cG 4) wL3.S0) (cL 3) (cG 4) (pOf edgeCap (cL 3) (cG 4)) wL3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL4_cG5_0 : edgeOk2 (kσ (cL 4) (cG 5) wL4.S0) (cL 4) (cG 5) (pOf edgeCap (cL 4) (cG 5)) wL4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL5_cG6_0 : edgeOk2 (kσ (cL 5) (cG 6) wL5.S0) (cL 5) (cG 6) (pOf edgeCap (cL 5) (cG 6)) wL5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL6_cG7_0 : edgeOk2 (kσ (cL 6) (cG 7) wL6.S0) (cL 6) (cG 7) (pOf edgeCap (cL 6) (cG 7)) wL6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL7_cG8_0 : edgeOk2 (kσ (cL 7) (cG 8) wL7.S0) (cL 7) (cG 8) (pOf edgeCap (cL 7) (cG 8)) wL7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL8_cG9_0 : edgeOk2 (kσ (cL 8) (cG 9) wL8.S0) (cL 8) (cG 9) (pOf edgeCap (cL 8) (cG 9)) wL8.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL9_cG10_0 : edgeOk2 (kσ (cL 9) (cG 10) wL9.S0) (cL 9) (cG 10) (pOf edgeCap (cL 9) (cG 10)) wL9.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL10_cG11_0 : edgeOk2 (kσ (cL 10) (cG 11) wL10.S0) (cL 10) (cG 11) (pOf edgeCap (cL 10) (cG 11)) wL10.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL11_cG12_0 : edgeOk2 (kσ (cL 11) (cG 12) wL11.S0) (cL 11) (cG 12) (pOf edgeCap (cL 11) (cG 12)) wL11.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL12_cG13_0 : edgeOk2 (kσ (cL 12) (cG 13) wL12.S0) (cL 12) (cG 13) (pOf edgeCap (cL 12) (cG 13)) wL12.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL13_cG14_0 : edgeOk2 (kσ (cL 13) (cG 14) wL13.S0) (cL 13) (cG 14) (pOf edgeCap (cL 13) (cG 14)) wL13.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL14_cG15_0 : edgeOk2 (kσ (cL 14) (cG 15) wL14.S0) (cL 14) (cG 15) (pOf edgeCap (cL 14) (cG 15)) wL14.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL15_cG16_0 : edgeOk2 (kσ (cL 15) (cG 16) wL15.S0) (cL 15) (cG 16) (pOf edgeCap (cL 15) (cG 16)) wL15.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL16_cG17_0 : edgeOk2 (kσ (cL 16) (cG 17) wL16.S0) (cL 16) (cG 17) (pOf edgeCap (cL 16) (cG 17)) wL16.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL17_cG18_0 : edgeOk2 (kσ (cL 17) (cG 18) wL17.S0) (cL 17) (cG 18) (pOf edgeCap (cL 17) (cG 18)) wL17.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL18_cG19_0 : edgeOk2 (kσ (cL 18) (cG 19) wL18.S0) (cL 18) (cG 19) (pOf edgeCap (cL 18) (cG 19)) wL18.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL19_cG20_0 : edgeOk2 (kσ (cL 19) (cG 20) wL19.S0) (cL 19) (cG 20) (pOf edgeCap (cL 19) (cG 20)) wL19.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL20_cG21_0 : edgeOk2 (kσ (cL 20) (cG 21) wL20.S0) (cL 20) (cG 21) (pOf edgeCap (cL 20) (cG 21)) wL20.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL21_cG22_0 : edgeOk2 (kσ (cL 21) (cG 22) wL21.S0) (cL 21) (cG 22) (pOf edgeCap (cL 21) (cG 22)) wL21.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL22_cG23_0 : edgeOk2 (kσ (cL 22) (cG 23) wL22.S0) (cL 22) (cG 23) (pOf edgeCap (cL 22) (cG 23)) wL22.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL23_cG24_0 : edgeOk2 (kσ (cL 23) (cG 24) wL23.S0) (cL 23) (cG 24) (pOf edgeCap (cL 23) (cG 24)) wL23.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL24_cG25_0 : edgeOk2 (kσ (cL 24) (cG 25) wL24.S0) (cL 24) (cG 25) (pOf edgeCap (cL 24) (cG 25)) wL24.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL25_cG26_0 : edgeOk2 (kσ (cL 25) (cG 26) wL25.S0) (cL 25) (cG 26) (pOf edgeCap (cL 25) (cG 26)) wL25.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL26_cG27_0 : edgeOk2 (kσ (cL 26) (cG 27) wL26.S0) (cL 26) (cG 27) (pOf edgeCap (cL 26) (cG 27)) wL26.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL27_cG28_0 : edgeOk2 (kσ (cL 27) (cG 28) wL27.S0) (cL 27) (cG 28) (pOf edgeCap (cL 27) (cG 28)) wL27.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL28_cG29_0 : edgeOk2 (kσ (cL 28) (cG 29) wL28.S0) (cL 28) (cG 29) (pOf edgeCap (cL 28) (cG 29)) wL28.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL29_cG30_0 : edgeOk2 (kσ (cL 29) (cG 30) wL29.S0) (cL 29) (cG 30) (pOf edgeCap (cL 29) (cG 30)) wL29.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cL30_cG31_0 : edgeOk2 (kσ (cL 30) (cG 31) wL30.S0) (cL 30) (cG 31) (pOf edgeCap (cL 30) (cG 31)) wL30.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cC1_cR_0 : edgeOk2 (kσ cC1 cR wC1.S0) cC1 cR (pOf edgeCap cC1 cR) wC1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cC1_cGr0_1 : edgeOk2 (kσ cC1 (cGr 0) wC1.S1) cC1 (cGr 0) (pOf edgeCap cC1 (cGr 0)) wC1.S1 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_0_cP0_0 : edgeOk2 (kσ (cM1 0) (cP 0) wM1_0.S0) (cM1 0) (cP 0) (pOf edgeCap (cM1 0) (cP 0)) wM1_0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA0_cGr1_0 : edgeOk2 (kσ (cA 0) (cGr 1) wA0.S0) (cA 0) (cGr 1) (pOf edgeCap (cA 0) (cGr 1)) wA0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA0_cR_1 : edgeOk2 (kσ (cA 0) cR wA0.S0) (cA 0) cR (pOf edgeCap (cA 0) cR) wA0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_1_cP1_0 : edgeOk2 (kσ (cM1 1) (cP 1) wM1_1.S0) (cM1 1) (cP 1) (pOf edgeCap (cM1 1) (cP 1)) wM1_1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA1_cGr2_0 : edgeOk2 (kσ (cA 1) (cGr 2) wA1.S0) (cA 1) (cGr 2) (pOf edgeCap (cA 1) (cGr 2)) wA1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA1_cR_1 : edgeOk2 (kσ (cA 1) cR wA1.S0) (cA 1) cR (pOf edgeCap (cA 1) cR) wA1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_2_cP2_0 : edgeOk2 (kσ (cM1 2) (cP 2) wM1_2.S0) (cM1 2) (cP 2) (pOf edgeCap (cM1 2) (cP 2)) wM1_2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA2_cGr3_0 : edgeOk2 (kσ (cA 2) (cGr 3) wA2.S0) (cA 2) (cGr 3) (pOf edgeCap (cA 2) (cGr 3)) wA2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA2_cR_1 : edgeOk2 (kσ (cA 2) cR wA2.S0) (cA 2) cR (pOf edgeCap (cA 2) cR) wA2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_3_cP3_0 : edgeOk2 (kσ (cM1 3) (cP 3) wM1_3.S0) (cM1 3) (cP 3) (pOf edgeCap (cM1 3) (cP 3)) wM1_3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA3_cGr4_0 : edgeOk2 (kσ (cA 3) (cGr 4) wA3.S0) (cA 3) (cGr 4) (pOf edgeCap (cA 3) (cGr 4)) wA3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA3_cR_1 : edgeOk2 (kσ (cA 3) cR wA3.S0) (cA 3) cR (pOf edgeCap (cA 3) cR) wA3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_4_cP4_0 : edgeOk2 (kσ (cM1 4) (cP 4) wM1_4.S0) (cM1 4) (cP 4) (pOf edgeCap (cM1 4) (cP 4)) wM1_4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA4_cGr5_0 : edgeOk2 (kσ (cA 4) (cGr 5) wA4.S0) (cA 4) (cGr 5) (pOf edgeCap (cA 4) (cGr 5)) wA4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA4_cR_1 : edgeOk2 (kσ (cA 4) cR wA4.S0) (cA 4) cR (pOf edgeCap (cA 4) cR) wA4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_5_cP5_0 : edgeOk2 (kσ (cM1 5) (cP 5) wM1_5.S0) (cM1 5) (cP 5) (pOf edgeCap (cM1 5) (cP 5)) wM1_5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA5_cGr6_0 : edgeOk2 (kσ (cA 5) (cGr 6) wA5.S0) (cA 5) (cGr 6) (pOf edgeCap (cA 5) (cGr 6)) wA5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA5_cR_1 : edgeOk2 (kσ (cA 5) cR wA5.S0) (cA 5) cR (pOf edgeCap (cA 5) cR) wA5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_6_cP6_0 : edgeOk2 (kσ (cM1 6) (cP 6) wM1_6.S0) (cM1 6) (cP 6) (pOf edgeCap (cM1 6) (cP 6)) wM1_6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA6_cGr7_0 : edgeOk2 (kσ (cA 6) (cGr 7) wA6.S0) (cA 6) (cGr 7) (pOf edgeCap (cA 6) (cGr 7)) wA6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA6_cR_1 : edgeOk2 (kσ (cA 6) cR wA6.S0) (cA 6) cR (pOf edgeCap (cA 6) cR) wA6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_7_cP7_0 : edgeOk2 (kσ (cM1 7) (cP 7) wM1_7.S0) (cM1 7) (cP 7) (pOf edgeCap (cM1 7) (cP 7)) wM1_7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cA7_cR_1 : edgeOk2 (kσ (cA 7) cR wA7.S0) (cA 7) cR (pOf edgeCap (cA 7) cR) wA7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cR_cW_0 : edgeOk2 (kσ cR cW wR.S0) cR cW (pOf edgeCap cR cW) wR.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cR_cK_1 : edgeOk2 (kσ cR cK wR.S1) cR cK (pOf edgeCap cR cK) wR.S1 dirtyAll = true := by
  decide +kernel
theorem edge_cKr_cK_0 : edgeOk2 (kσ cKr cK wKr.S0) cKr cK (pOf edgeCap cKr cK) wKr.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cKr_cW_1 : edgeOk2 (kσ cKr cW wKr.S1) cKr cW (pOf edgeCap cKr cW) wKr.S1 dirtyAll = true := by
  decide +kernel


/-! ## The calls: each call leaf's edge to the cut after it (`callOk2`)

`memset` of the block's lanes (`c0`, its second leaf, to `cM0`, no results: `cM0` names only callee-saved
registers), `memcpy` of the lanes to the states (`cL j` to `cC1`), `memset` of the 4-way lanes (`cGr q` to `cM1 q`),
`keccak_f` (`cK` to `cKr`); the last three with the caller-saved registers results (`cRes`), each callee's writes
in the frame within `clim`. -/

/-- The caller-saved registers, each its ghost. -/
def cRes : List (Reg64 × Nat) :=
  [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11].map fun r => (r, 100 + r.idx)

/-- A call edge's ghosts. -/
def cσ (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  ProverAsm.Layout.FillJob.Block.mkσ edgeCap (res.map (·.2)) A B S

theorem call_c0_cM0 : callOk2 (cσ [] c0 cM0 w0.S1) [] [] c0 cM0 (pOf edgeCap c0 cM0) w0.S1 dirtyAll
    [(0, 3600, 10000)] [] = true := by
  decide +kernel
theorem call_cL0_cC1 : callOk2 (cσ cRes (cL 0) cC1 wL0.S1) cRes [] (cL 0) cC1 (pOf edgeCap (cL 0) cC1) wL0.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL1_cC1 : callOk2 (cσ cRes (cL 1) cC1 wL1.S1) cRes [] (cL 1) cC1 (pOf edgeCap (cL 1) cC1) wL1.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL2_cC1 : callOk2 (cσ cRes (cL 2) cC1 wL2.S1) cRes [] (cL 2) cC1 (pOf edgeCap (cL 2) cC1) wL2.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL3_cC1 : callOk2 (cσ cRes (cL 3) cC1 wL3.S1) cRes [] (cL 3) cC1 (pOf edgeCap (cL 3) cC1) wL3.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL4_cC1 : callOk2 (cσ cRes (cL 4) cC1 wL4.S1) cRes [] (cL 4) cC1 (pOf edgeCap (cL 4) cC1) wL4.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL5_cC1 : callOk2 (cσ cRes (cL 5) cC1 wL5.S1) cRes [] (cL 5) cC1 (pOf edgeCap (cL 5) cC1) wL5.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL6_cC1 : callOk2 (cσ cRes (cL 6) cC1 wL6.S1) cRes [] (cL 6) cC1 (pOf edgeCap (cL 6) cC1) wL6.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL7_cC1 : callOk2 (cσ cRes (cL 7) cC1 wL7.S1) cRes [] (cL 7) cC1 (pOf edgeCap (cL 7) cC1) wL7.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL8_cC1 : callOk2 (cσ cRes (cL 8) cC1 wL8.S1) cRes [] (cL 8) cC1 (pOf edgeCap (cL 8) cC1) wL8.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL9_cC1 : callOk2 (cσ cRes (cL 9) cC1 wL9.S1) cRes [] (cL 9) cC1 (pOf edgeCap (cL 9) cC1) wL9.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL10_cC1 : callOk2 (cσ cRes (cL 10) cC1 wL10.S1) cRes [] (cL 10) cC1 (pOf edgeCap (cL 10) cC1) wL10.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL11_cC1 : callOk2 (cσ cRes (cL 11) cC1 wL11.S1) cRes [] (cL 11) cC1 (pOf edgeCap (cL 11) cC1) wL11.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL12_cC1 : callOk2 (cσ cRes (cL 12) cC1 wL12.S1) cRes [] (cL 12) cC1 (pOf edgeCap (cL 12) cC1) wL12.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL13_cC1 : callOk2 (cσ cRes (cL 13) cC1 wL13.S1) cRes [] (cL 13) cC1 (pOf edgeCap (cL 13) cC1) wL13.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL14_cC1 : callOk2 (cσ cRes (cL 14) cC1 wL14.S1) cRes [] (cL 14) cC1 (pOf edgeCap (cL 14) cC1) wL14.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL15_cC1 : callOk2 (cσ cRes (cL 15) cC1 wL15.S1) cRes [] (cL 15) cC1 (pOf edgeCap (cL 15) cC1) wL15.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL16_cC1 : callOk2 (cσ cRes (cL 16) cC1 wL16.S1) cRes [] (cL 16) cC1 (pOf edgeCap (cL 16) cC1) wL16.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL17_cC1 : callOk2 (cσ cRes (cL 17) cC1 wL17.S1) cRes [] (cL 17) cC1 (pOf edgeCap (cL 17) cC1) wL17.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL18_cC1 : callOk2 (cσ cRes (cL 18) cC1 wL18.S1) cRes [] (cL 18) cC1 (pOf edgeCap (cL 18) cC1) wL18.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL19_cC1 : callOk2 (cσ cRes (cL 19) cC1 wL19.S1) cRes [] (cL 19) cC1 (pOf edgeCap (cL 19) cC1) wL19.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL20_cC1 : callOk2 (cσ cRes (cL 20) cC1 wL20.S1) cRes [] (cL 20) cC1 (pOf edgeCap (cL 20) cC1) wL20.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL21_cC1 : callOk2 (cσ cRes (cL 21) cC1 wL21.S1) cRes [] (cL 21) cC1 (pOf edgeCap (cL 21) cC1) wL21.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL22_cC1 : callOk2 (cσ cRes (cL 22) cC1 wL22.S1) cRes [] (cL 22) cC1 (pOf edgeCap (cL 22) cC1) wL22.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL23_cC1 : callOk2 (cσ cRes (cL 23) cC1 wL23.S1) cRes [] (cL 23) cC1 (pOf edgeCap (cL 23) cC1) wL23.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL24_cC1 : callOk2 (cσ cRes (cL 24) cC1 wL24.S1) cRes [] (cL 24) cC1 (pOf edgeCap (cL 24) cC1) wL24.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL25_cC1 : callOk2 (cσ cRes (cL 25) cC1 wL25.S1) cRes [] (cL 25) cC1 (pOf edgeCap (cL 25) cC1) wL25.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL26_cC1 : callOk2 (cσ cRes (cL 26) cC1 wL26.S1) cRes [] (cL 26) cC1 (pOf edgeCap (cL 26) cC1) wL26.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL27_cC1 : callOk2 (cσ cRes (cL 27) cC1 wL27.S1) cRes [] (cL 27) cC1 (pOf edgeCap (cL 27) cC1) wL27.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL28_cC1 : callOk2 (cσ cRes (cL 28) cC1 wL28.S1) cRes [] (cL 28) cC1 (pOf edgeCap (cL 28) cC1) wL28.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL29_cC1 : callOk2 (cσ cRes (cL 29) cC1 wL29.S1) cRes [] (cL 29) cC1 (pOf edgeCap (cL 29) cC1) wL29.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL30_cC1 : callOk2 (cσ cRes (cL 30) cC1 wL30.S1) cRes [] (cL 30) cC1 (pOf edgeCap (cL 30) cC1) wL30.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cL31_cC1 : callOk2 (cσ cRes (cL 31) cC1 wL31.S1) cRes [] (cL 31) cC1 (pOf edgeCap (cL 31) cC1) wL31.S1
    dirtyAll [(0, 10000, 16400)] [] = true := by
  decide +kernel
theorem call_cGr0_cM1 : callOk2 (cσ cRes (cGr 0) (cM1 0) wGr0.S0) cRes [] (cGr 0) (cM1 0)
    (pOf edgeCap (cGr 0) (cM1 0)) wGr0.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr1_cM1 : callOk2 (cσ cRes (cGr 1) (cM1 1) wGr1.S0) cRes [] (cGr 1) (cM1 1)
    (pOf edgeCap (cGr 1) (cM1 1)) wGr1.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr2_cM1 : callOk2 (cσ cRes (cGr 2) (cM1 2) wGr2.S0) cRes [] (cGr 2) (cM1 2)
    (pOf edgeCap (cGr 2) (cM1 2)) wGr2.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr3_cM1 : callOk2 (cσ cRes (cGr 3) (cM1 3) wGr3.S0) cRes [] (cGr 3) (cM1 3)
    (pOf edgeCap (cGr 3) (cM1 3)) wGr3.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr4_cM1 : callOk2 (cσ cRes (cGr 4) (cM1 4) wGr4.S0) cRes [] (cGr 4) (cM1 4)
    (pOf edgeCap (cGr 4) (cM1 4)) wGr4.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr5_cM1 : callOk2 (cσ cRes (cGr 5) (cM1 5) wGr5.S0) cRes [] (cGr 5) (cM1 5)
    (pOf edgeCap (cGr 5) (cM1 5)) wGr5.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr6_cM1 : callOk2 (cσ cRes (cGr 6) (cM1 6) wGr6.S0) cRes [] (cGr 6) (cM1 6)
    (pOf edgeCap (cGr 6) (cM1 6)) wGr6.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cGr7_cM1 : callOk2 (cσ cRes (cGr 7) (cM1 7) wGr7.S0) cRes [] (cGr 7) (cM1 7)
    (pOf edgeCap (cGr 7) (cM1 7)) wGr7.S0 dirtyAll [(0, 1768, 2568)] [] = true := by
  decide +kernel
theorem call_cK_cKr : callOk2 (cσ cRes cK cKr wK.S0) cRes [] cK cKr (pOf edgeCap cK cKr) wK.S0 dirtyAll
    [(0, 10000, 16400)] [] = true := by
  decide +kernel

/-! ## The leaves' facts the steps use, checked here with the walks' states -/

/-- The ghosts every edge keeps: the frame's base and the start's (`Keccak.keepG`). -/
def keepL : List Nat :=
  [17, 18, 19, 20, 21, 22, 23, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
    210, 211, 1003, 1039, 1041, 1080, 1081, 1082, 1083, 1119, 1120, 1121, 1122]

/-- The block's rows, as the start computes them: `min (nRows - 32 t) R14`. -/
def nS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 101) (.var 115)) (.var 114))) (.var 114)
    (.bin .sub .W64 (.var 101) (.var 115))

theorem leaf_c0_0 :
    svKeep (kσ c0 cE w0.S0) (keepL ++ [103, 105, 112, 113, 114]) = true ∧ w0.S0.mem = [] := by
  decide +kernel

theorem leaf_c0_1 :
    svKeep (cσ [] c0 cM0 w0.S1) keepL = true ∧
    svIs (cσ [] c0 cM0 w0.S1) [(1006, nS), (1007, .var 112), (1040, .var 103), (1043, .var 114), (1117, .var 101)] = true ∧
    w0.S1.reg .rdi = some (.ptr 0 3600) ∧ w0.S1.reg .rsi = some (.lit 0) ∧ w0.S1.reg .rdx = some (.lit 6400) ∧
    w0.S1.reg .rsp = some (.ptr 0 0) ∧ writesWithin w0.S1 [(0, 0, 16400)] = true := by
  decide +kernel


/-- The gather's words the edge `cM0`→`cG 0` computes: the lanes' length, `8 h`, the lane offsets (`laneIxG`), lane
0's count past `32 t`, the addresses of lanes 0 and 1 of row `32 t`, `16 h`, the rows' end. -/
def cM0sv : List (Nat × Sym) := [
  (104, .var 41),
  (115, .bin .mul .W64 (.var 47) (.lit 8)),
  (1092, .bin .add .W64 (.var 47) (.var 1003)),
  (1088, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 2))),
  (1084, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2)))),
  (1104, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 4))),
  (1108, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4)))),
  (1156, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 2))),
  (1140, .bin .sub .W64 (.bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 8))) (.var 47)),
  (1152, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 8))),
  (1148, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8)))),
  (1144, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2))),
  (1139, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2))),
  (1138, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 4))),
  (1137, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 4))),
  (1136, .bin .add .W64 (.var 1003) (.bin .sub .W64 (.bin .shl .W64 (.var 47) (.lit 4)) (.bin .add .W64 (.var 47) (.var 47)))),
  (1135, .bin .add .W64 (.var 1003) (.bin .add .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2)))),
  (1134, .bin .add .W64 (.var 1003) (.bin .shl .W64 (.var 47) (.lit 4))),
  (1133, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .shl .W64 (.var 47) (.lit 4))),
  (1132, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8))) (.lit 2))),
  (1131, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8))) (.lit 2))),
  (1130, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4))),
  (1129, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4))),
  (1128, .bin .add .W64 (.var 1003) (.bin .add .W64 (.bin .add .W64 (.var 47) (.var 47)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4)))),
  (1127, .bin .sub .W64 (.bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 8))) (.var 47)),
  (1126, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 8))),
  (1096, .ite (.cmp .ult .W64 (.var 41) (.var 1003)) (.lit 0) (.bin .sub .W64 (.var 41) (.var 1003))),
  (1123, .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.lit 8))),
  (1124, .bin .add .W64 (.var 1041) (.var 40)),
  (1042, .bin .shl .W64 (.var 47) (.lit 4)),
  (1125, .bin .add .W64 (.lit 3592) (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.var 1006) (.lit 200))))]

theorem leaf_cM0_1 :
    svKeep (kσ cM0 (cG 0) wM0.S1) (keepL ++ [1006, 1007, 1040, 1043, 1117]) = true ∧
    svIs (kσ cM0 (cG 0) wM0.S1) cM0sv = true ∧ writesWithin wM0.S1 [(0, 0, 3600)] = true := by
  decide +kernel


/-! ## The gather's head: its bounds checks and its edge to the loads

Each leaf of `cG j`'s walk is a failed bounds check (a call of `panic_bounds_check`, 2704) under one of
`panicConds j`, which the gather's words refute (`Keccak.StepsGather`), or the edge to `cL j` with the 25 lanes'
addresses `laneKey j l` (regions 21 to 45, new: `pOf` is 21). -/

/-- A failed bounds check of row `j`: lane 0's count past `32 t` (ghost 1096) is `j`, or lane `c`'s index `x + j`
(`x` the ghost of its offset, `laneIxG`) at least the lanes' length (ghost 104). -/
def panicConds (j : Nat) : List SBool :=
  .cmp .eq .W64 (.var 1096) (.lit j) :: laneIxG.flatMap fun q =>
    [.not (.cmp .ult .W64 (.bin .add .W64 (.var q.1) (.lit j)) (.var 104)),
      .not (.cmp .ult .W64 (.bin .add .W64 (.lit j) (.var q.1)) (.var 104)),
      .not (.cmp .ult .W64 (.var q.1) (.var 104))]

/-- The ghosts the gather keeps: `keepL`, `PostW`'s, its words (`GatherW`). -/
def gatherKeep : List Nat :=
  keepL ++ [1006, 1007, 1040, 1043, 1117, 104, 1096, 1123, 1124, 1042, 115, 1125] ++ laneIxG.map (·.1)

/-- **`cG j`'s leaves**: each a failed bounds check, or the edge to `cL j`. -/
def GOk (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (lf.stop == .at 2704 && lf.conds.any fun p => p.2 && decide (p.1 ∈ panicConds j)) ||
    (lf.stop == .at 288 &&
      edgeOk2 (kσ (cG j) (cL j) lf.S) (cG j) (cL j) (pOf edgeCap (cG j) (cL j)) lf.S dirtyAll &&
      svKeep (kσ (cG j) (cL j) lf.S) gatherKeep &&
      svIs (kσ (cG j) (cL j) lf.S) ((List.range 25).map fun l => (60 + l, laneKey j l)) &&
      writesWithin lf.S [(0, 0, 3600)] && decide (pOf edgeCap (cG j) (cL j) = 21))

theorem chk_cG0 : ∀ lv, run code jt cuts (cG 0).i (cG 0).S = some lv → GOk 0 lv = true := by
  intro lv h
  rw [wG0] at h
  cases h
  decide +kernel
theorem chk_cG1 : ∀ lv, run code jt cuts (cG 1).i (cG 1).S = some lv → GOk 1 lv = true := by
  intro lv h
  rw [wG1] at h
  cases h
  decide +kernel
theorem chk_cG2 : ∀ lv, run code jt cuts (cG 2).i (cG 2).S = some lv → GOk 2 lv = true := by
  intro lv h
  rw [wG2] at h
  cases h
  decide +kernel
theorem chk_cG3 : ∀ lv, run code jt cuts (cG 3).i (cG 3).S = some lv → GOk 3 lv = true := by
  intro lv h
  rw [wG3] at h
  cases h
  decide +kernel
theorem chk_cG4 : ∀ lv, run code jt cuts (cG 4).i (cG 4).S = some lv → GOk 4 lv = true := by
  intro lv h
  rw [wG4] at h
  cases h
  decide +kernel
theorem chk_cG5 : ∀ lv, run code jt cuts (cG 5).i (cG 5).S = some lv → GOk 5 lv = true := by
  intro lv h
  rw [wG5] at h
  cases h
  decide +kernel
theorem chk_cG6 : ∀ lv, run code jt cuts (cG 6).i (cG 6).S = some lv → GOk 6 lv = true := by
  intro lv h
  rw [wG6] at h
  cases h
  decide +kernel
theorem chk_cG7 : ∀ lv, run code jt cuts (cG 7).i (cG 7).S = some lv → GOk 7 lv = true := by
  intro lv h
  rw [wG7] at h
  cases h
  decide +kernel
theorem chk_cG8 : ∀ lv, run code jt cuts (cG 8).i (cG 8).S = some lv → GOk 8 lv = true := by
  intro lv h
  rw [wG8] at h
  cases h
  decide +kernel
theorem chk_cG9 : ∀ lv, run code jt cuts (cG 9).i (cG 9).S = some lv → GOk 9 lv = true := by
  intro lv h
  rw [wG9] at h
  cases h
  decide +kernel
theorem chk_cG10 : ∀ lv, run code jt cuts (cG 10).i (cG 10).S = some lv → GOk 10 lv = true := by
  intro lv h
  rw [wG10] at h
  cases h
  decide +kernel
theorem chk_cG11 : ∀ lv, run code jt cuts (cG 11).i (cG 11).S = some lv → GOk 11 lv = true := by
  intro lv h
  rw [wG11] at h
  cases h
  decide +kernel
theorem chk_cG12 : ∀ lv, run code jt cuts (cG 12).i (cG 12).S = some lv → GOk 12 lv = true := by
  intro lv h
  rw [wG12] at h
  cases h
  decide +kernel
theorem chk_cG13 : ∀ lv, run code jt cuts (cG 13).i (cG 13).S = some lv → GOk 13 lv = true := by
  intro lv h
  rw [wG13] at h
  cases h
  decide +kernel
theorem chk_cG14 : ∀ lv, run code jt cuts (cG 14).i (cG 14).S = some lv → GOk 14 lv = true := by
  intro lv h
  rw [wG14] at h
  cases h
  decide +kernel
theorem chk_cG15 : ∀ lv, run code jt cuts (cG 15).i (cG 15).S = some lv → GOk 15 lv = true := by
  intro lv h
  rw [wG15] at h
  cases h
  decide +kernel
theorem chk_cG16 : ∀ lv, run code jt cuts (cG 16).i (cG 16).S = some lv → GOk 16 lv = true := by
  intro lv h
  rw [wG16] at h
  cases h
  decide +kernel
theorem chk_cG17 : ∀ lv, run code jt cuts (cG 17).i (cG 17).S = some lv → GOk 17 lv = true := by
  intro lv h
  rw [wG17] at h
  cases h
  decide +kernel
theorem chk_cG18 : ∀ lv, run code jt cuts (cG 18).i (cG 18).S = some lv → GOk 18 lv = true := by
  intro lv h
  rw [wG18] at h
  cases h
  decide +kernel
theorem chk_cG19 : ∀ lv, run code jt cuts (cG 19).i (cG 19).S = some lv → GOk 19 lv = true := by
  intro lv h
  rw [wG19] at h
  cases h
  decide +kernel
theorem chk_cG20 : ∀ lv, run code jt cuts (cG 20).i (cG 20).S = some lv → GOk 20 lv = true := by
  intro lv h
  rw [wG20] at h
  cases h
  decide +kernel
theorem chk_cG21 : ∀ lv, run code jt cuts (cG 21).i (cG 21).S = some lv → GOk 21 lv = true := by
  intro lv h
  rw [wG21] at h
  cases h
  decide +kernel
theorem chk_cG22 : ∀ lv, run code jt cuts (cG 22).i (cG 22).S = some lv → GOk 22 lv = true := by
  intro lv h
  rw [wG22] at h
  cases h
  decide +kernel
theorem chk_cG23 : ∀ lv, run code jt cuts (cG 23).i (cG 23).S = some lv → GOk 23 lv = true := by
  intro lv h
  rw [wG23] at h
  cases h
  decide +kernel
theorem chk_cG24 : ∀ lv, run code jt cuts (cG 24).i (cG 24).S = some lv → GOk 24 lv = true := by
  intro lv h
  rw [wG24] at h
  cases h
  decide +kernel
theorem chk_cG25 : ∀ lv, run code jt cuts (cG 25).i (cG 25).S = some lv → GOk 25 lv = true := by
  intro lv h
  rw [wG25] at h
  cases h
  decide +kernel
theorem chk_cG26 : ∀ lv, run code jt cuts (cG 26).i (cG 26).S = some lv → GOk 26 lv = true := by
  intro lv h
  rw [wG26] at h
  cases h
  decide +kernel
theorem chk_cG27 : ∀ lv, run code jt cuts (cG 27).i (cG 27).S = some lv → GOk 27 lv = true := by
  intro lv h
  rw [wG27] at h
  cases h
  decide +kernel
theorem chk_cG28 : ∀ lv, run code jt cuts (cG 28).i (cG 28).S = some lv → GOk 28 lv = true := by
  intro lv h
  rw [wG28] at h
  cases h
  decide +kernel
theorem chk_cG29 : ∀ lv, run code jt cuts (cG 29).i (cG 29).S = some lv → GOk 29 lv = true := by
  intro lv h
  rw [wG29] at h
  cases h
  decide +kernel
theorem chk_cG30 : ∀ lv, run code jt cuts (cG 30).i (cG 30).S = some lv → GOk 30 lv = true := by
  intro lv h
  rw [wG30] at h
  cases h
  decide +kernel
theorem chk_cG31 : ∀ lv, run code jt cuts (cG 31).i (cG 31).S = some lv → GOk 31 lv = true := by
  intro lv h
  rw [wG31] at h
  cases h
  decide +kernel


/-! ## The gather's loads: the row's lanes stored, to the next row or to the copy -/

/-- Row `j`'s 25 lanes stored at `3592 + 200 j` (region 0's `3600 + 200 j`), lane `l` the word loaded from region
`21 + l`. -/
def rowWs (j : Nat) (S : SState) : Bool :=
  (List.range 25).all fun l => (List.range 8).all fun u =>
    findWrite 0 (3600 + 200 * j + 8 * l + u) S.mem == some (.load (21 + l) 0 8, u)

/-- The loads' test: R9 past row `j` is not the rows' end. -/
def lastCond (j : Nat) : SBool := .not (.cmp .eq .W64 (.ptr 0 (3800 + 200 * j)) (.var 1125))

/-- **`cL j`'s leaves**: to `cG (j + 1)` (none from row 31), or `memcpy` of the lanes to the states and `cC1`. -/
def LOk (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (lf.stop == .at 189 && lf.conds.contains (lastCond j, true) &&
      (decide (j = 31) ||
        edgeOk2 (kσ (cL j) (cG (j + 1)) lf.S) (cL j) (cG (j + 1)) (pOf edgeCap (cL j) (cG (j + 1))) lf.S dirtyAll &&
        svKeep (kσ (cL j) (cG (j + 1)) lf.S) gatherKeep && rowWs j lf.S &&
        writesWithin lf.S [(0, 3600 + 200 * j, 3800 + 200 * j)])) ||
    (lf.stop == .callAt (.load 6 0 8) 405 && lf.conds.contains (lastCond j, false) &&
      callOk2 (cσ cRes (cL j) cC1 lf.S) cRes [] (cL j) cC1 (pOf edgeCap (cL j) cC1) lf.S dirtyAll [(0, 10000, 16400)] [] &&
      decide (cC1.rs.length ≤ pOf edgeCap (cL j) cC1) &&
      svKeep (cσ cRes (cL j) cC1 lf.S) (keepL ++ [1006, 1007, 1040, 1043, 1117]) && rowWs j lf.S &&
      lf.S.reg .rdi == some (.ptr 0 10000) && lf.S.reg .rsi == some (.ptr 0 3600) &&
      lf.S.reg .rdx == some (.lit 6400) && lf.S.reg .rsp == some (.ptr 0 0) &&
      writesWithin lf.S [(0, 0, 8), (0, 3600 + 200 * j, 3800 + 200 * j)] && writesWithin lf.S [(0, 0, 51496)])

theorem chk_cL0 : ∀ lv, run code jt cuts (cL 0).i (cL 0).S = some lv → LOk 0 lv = true := by
  intro lv h
  rw [wL0] at h
  cases h
  decide +kernel
theorem chk_cL1 : ∀ lv, run code jt cuts (cL 1).i (cL 1).S = some lv → LOk 1 lv = true := by
  intro lv h
  rw [wL1] at h
  cases h
  decide +kernel
theorem chk_cL2 : ∀ lv, run code jt cuts (cL 2).i (cL 2).S = some lv → LOk 2 lv = true := by
  intro lv h
  rw [wL2] at h
  cases h
  decide +kernel
theorem chk_cL3 : ∀ lv, run code jt cuts (cL 3).i (cL 3).S = some lv → LOk 3 lv = true := by
  intro lv h
  rw [wL3] at h
  cases h
  decide +kernel
theorem chk_cL4 : ∀ lv, run code jt cuts (cL 4).i (cL 4).S = some lv → LOk 4 lv = true := by
  intro lv h
  rw [wL4] at h
  cases h
  decide +kernel
theorem chk_cL5 : ∀ lv, run code jt cuts (cL 5).i (cL 5).S = some lv → LOk 5 lv = true := by
  intro lv h
  rw [wL5] at h
  cases h
  decide +kernel
theorem chk_cL6 : ∀ lv, run code jt cuts (cL 6).i (cL 6).S = some lv → LOk 6 lv = true := by
  intro lv h
  rw [wL6] at h
  cases h
  decide +kernel
theorem chk_cL7 : ∀ lv, run code jt cuts (cL 7).i (cL 7).S = some lv → LOk 7 lv = true := by
  intro lv h
  rw [wL7] at h
  cases h
  decide +kernel
theorem chk_cL8 : ∀ lv, run code jt cuts (cL 8).i (cL 8).S = some lv → LOk 8 lv = true := by
  intro lv h
  rw [wL8] at h
  cases h
  decide +kernel
theorem chk_cL9 : ∀ lv, run code jt cuts (cL 9).i (cL 9).S = some lv → LOk 9 lv = true := by
  intro lv h
  rw [wL9] at h
  cases h
  decide +kernel
theorem chk_cL10 : ∀ lv, run code jt cuts (cL 10).i (cL 10).S = some lv → LOk 10 lv = true := by
  intro lv h
  rw [wL10] at h
  cases h
  decide +kernel
theorem chk_cL11 : ∀ lv, run code jt cuts (cL 11).i (cL 11).S = some lv → LOk 11 lv = true := by
  intro lv h
  rw [wL11] at h
  cases h
  decide +kernel
theorem chk_cL12 : ∀ lv, run code jt cuts (cL 12).i (cL 12).S = some lv → LOk 12 lv = true := by
  intro lv h
  rw [wL12] at h
  cases h
  decide +kernel
theorem chk_cL13 : ∀ lv, run code jt cuts (cL 13).i (cL 13).S = some lv → LOk 13 lv = true := by
  intro lv h
  rw [wL13] at h
  cases h
  decide +kernel
theorem chk_cL14 : ∀ lv, run code jt cuts (cL 14).i (cL 14).S = some lv → LOk 14 lv = true := by
  intro lv h
  rw [wL14] at h
  cases h
  decide +kernel
theorem chk_cL15 : ∀ lv, run code jt cuts (cL 15).i (cL 15).S = some lv → LOk 15 lv = true := by
  intro lv h
  rw [wL15] at h
  cases h
  decide +kernel
theorem chk_cL16 : ∀ lv, run code jt cuts (cL 16).i (cL 16).S = some lv → LOk 16 lv = true := by
  intro lv h
  rw [wL16] at h
  cases h
  decide +kernel
theorem chk_cL17 : ∀ lv, run code jt cuts (cL 17).i (cL 17).S = some lv → LOk 17 lv = true := by
  intro lv h
  rw [wL17] at h
  cases h
  decide +kernel
theorem chk_cL18 : ∀ lv, run code jt cuts (cL 18).i (cL 18).S = some lv → LOk 18 lv = true := by
  intro lv h
  rw [wL18] at h
  cases h
  decide +kernel
theorem chk_cL19 : ∀ lv, run code jt cuts (cL 19).i (cL 19).S = some lv → LOk 19 lv = true := by
  intro lv h
  rw [wL19] at h
  cases h
  decide +kernel
theorem chk_cL20 : ∀ lv, run code jt cuts (cL 20).i (cL 20).S = some lv → LOk 20 lv = true := by
  intro lv h
  rw [wL20] at h
  cases h
  decide +kernel
theorem chk_cL21 : ∀ lv, run code jt cuts (cL 21).i (cL 21).S = some lv → LOk 21 lv = true := by
  intro lv h
  rw [wL21] at h
  cases h
  decide +kernel
theorem chk_cL22 : ∀ lv, run code jt cuts (cL 22).i (cL 22).S = some lv → LOk 22 lv = true := by
  intro lv h
  rw [wL22] at h
  cases h
  decide +kernel
theorem chk_cL23 : ∀ lv, run code jt cuts (cL 23).i (cL 23).S = some lv → LOk 23 lv = true := by
  intro lv h
  rw [wL23] at h
  cases h
  decide +kernel
theorem chk_cL24 : ∀ lv, run code jt cuts (cL 24).i (cL 24).S = some lv → LOk 24 lv = true := by
  intro lv h
  rw [wL24] at h
  cases h
  decide +kernel
theorem chk_cL25 : ∀ lv, run code jt cuts (cL 25).i (cL 25).S = some lv → LOk 25 lv = true := by
  intro lv h
  rw [wL25] at h
  cases h
  decide +kernel
theorem chk_cL26 : ∀ lv, run code jt cuts (cL 26).i (cL 26).S = some lv → LOk 26 lv = true := by
  intro lv h
  rw [wL26] at h
  cases h
  decide +kernel
theorem chk_cL27 : ∀ lv, run code jt cuts (cL 27).i (cL 27).S = some lv → LOk 27 lv = true := by
  intro lv h
  rw [wL27] at h
  cases h
  decide +kernel
theorem chk_cL28 : ∀ lv, run code jt cuts (cL 28).i (cL 28).S = some lv → LOk 28 lv = true := by
  intro lv h
  rw [wL28] at h
  cases h
  decide +kernel
theorem chk_cL29 : ∀ lv, run code jt cuts (cL 29).i (cL 29).S = some lv → LOk 29 lv = true := by
  intro lv h
  rw [wL29] at h
  cases h
  decide +kernel
theorem chk_cL30 : ∀ lv, run code jt cuts (cL 30).i (cL 30).S = some lv → LOk 30 lv = true := by
  intro lv h
  rw [wL30] at h
  cases h
  decide +kernel
theorem chk_cL31 : ∀ lv, run code jt cuts (cL 31).i (cL 31).S = some lv → LOk 31 lv = true := by
  intro lv h
  rw [wL31] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
