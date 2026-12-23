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
open ProverAsm.Layout.FillJob.Block (pOf)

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
theorem edge_cG0_cL0_25 : edgeOk2 (kσ (cG 0) (cL 0) wG0.S25) (cG 0) (cL 0) (pOf edgeCap (cG 0) (cL 0)) wG0.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG1_cL1_25 : edgeOk2 (kσ (cG 1) (cL 1) wG1.S25) (cG 1) (cL 1) (pOf edgeCap (cG 1) (cL 1)) wG1.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG2_cL2_25 : edgeOk2 (kσ (cG 2) (cL 2) wG2.S25) (cG 2) (cL 2) (pOf edgeCap (cG 2) (cL 2)) wG2.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG3_cL3_25 : edgeOk2 (kσ (cG 3) (cL 3) wG3.S25) (cG 3) (cL 3) (pOf edgeCap (cG 3) (cL 3)) wG3.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG4_cL4_25 : edgeOk2 (kσ (cG 4) (cL 4) wG4.S25) (cG 4) (cL 4) (pOf edgeCap (cG 4) (cL 4)) wG4.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG5_cL5_25 : edgeOk2 (kσ (cG 5) (cL 5) wG5.S25) (cG 5) (cL 5) (pOf edgeCap (cG 5) (cL 5)) wG5.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG6_cL6_25 : edgeOk2 (kσ (cG 6) (cL 6) wG6.S25) (cG 6) (cL 6) (pOf edgeCap (cG 6) (cL 6)) wG6.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG7_cL7_25 : edgeOk2 (kσ (cG 7) (cL 7) wG7.S25) (cG 7) (cL 7) (pOf edgeCap (cG 7) (cL 7)) wG7.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG8_cL8_25 : edgeOk2 (kσ (cG 8) (cL 8) wG8.S25) (cG 8) (cL 8) (pOf edgeCap (cG 8) (cL 8)) wG8.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG9_cL9_25 : edgeOk2 (kσ (cG 9) (cL 9) wG9.S25) (cG 9) (cL 9) (pOf edgeCap (cG 9) (cL 9)) wG9.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG10_cL10_25 : edgeOk2 (kσ (cG 10) (cL 10) wG10.S25) (cG 10) (cL 10) (pOf edgeCap (cG 10) (cL 10)) wG10.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG11_cL11_25 : edgeOk2 (kσ (cG 11) (cL 11) wG11.S25) (cG 11) (cL 11) (pOf edgeCap (cG 11) (cL 11)) wG11.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG12_cL12_25 : edgeOk2 (kσ (cG 12) (cL 12) wG12.S25) (cG 12) (cL 12) (pOf edgeCap (cG 12) (cL 12)) wG12.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG13_cL13_25 : edgeOk2 (kσ (cG 13) (cL 13) wG13.S25) (cG 13) (cL 13) (pOf edgeCap (cG 13) (cL 13)) wG13.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG14_cL14_25 : edgeOk2 (kσ (cG 14) (cL 14) wG14.S25) (cG 14) (cL 14) (pOf edgeCap (cG 14) (cL 14)) wG14.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG15_cL15_25 : edgeOk2 (kσ (cG 15) (cL 15) wG15.S25) (cG 15) (cL 15) (pOf edgeCap (cG 15) (cL 15)) wG15.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG16_cL16_25 : edgeOk2 (kσ (cG 16) (cL 16) wG16.S25) (cG 16) (cL 16) (pOf edgeCap (cG 16) (cL 16)) wG16.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG17_cL17_25 : edgeOk2 (kσ (cG 17) (cL 17) wG17.S25) (cG 17) (cL 17) (pOf edgeCap (cG 17) (cL 17)) wG17.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG18_cL18_25 : edgeOk2 (kσ (cG 18) (cL 18) wG18.S25) (cG 18) (cL 18) (pOf edgeCap (cG 18) (cL 18)) wG18.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG19_cL19_25 : edgeOk2 (kσ (cG 19) (cL 19) wG19.S25) (cG 19) (cL 19) (pOf edgeCap (cG 19) (cL 19)) wG19.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG20_cL20_25 : edgeOk2 (kσ (cG 20) (cL 20) wG20.S25) (cG 20) (cL 20) (pOf edgeCap (cG 20) (cL 20)) wG20.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG21_cL21_25 : edgeOk2 (kσ (cG 21) (cL 21) wG21.S25) (cG 21) (cL 21) (pOf edgeCap (cG 21) (cL 21)) wG21.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG22_cL22_25 : edgeOk2 (kσ (cG 22) (cL 22) wG22.S25) (cG 22) (cL 22) (pOf edgeCap (cG 22) (cL 22)) wG22.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG23_cL23_25 : edgeOk2 (kσ (cG 23) (cL 23) wG23.S25) (cG 23) (cL 23) (pOf edgeCap (cG 23) (cL 23)) wG23.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG24_cL24_25 : edgeOk2 (kσ (cG 24) (cL 24) wG24.S25) (cG 24) (cL 24) (pOf edgeCap (cG 24) (cL 24)) wG24.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG25_cL25_25 : edgeOk2 (kσ (cG 25) (cL 25) wG25.S25) (cG 25) (cL 25) (pOf edgeCap (cG 25) (cL 25)) wG25.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG26_cL26_25 : edgeOk2 (kσ (cG 26) (cL 26) wG26.S25) (cG 26) (cL 26) (pOf edgeCap (cG 26) (cL 26)) wG26.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG27_cL27_25 : edgeOk2 (kσ (cG 27) (cL 27) wG27.S25) (cG 27) (cL 27) (pOf edgeCap (cG 27) (cL 27)) wG27.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG28_cL28_25 : edgeOk2 (kσ (cG 28) (cL 28) wG28.S25) (cG 28) (cL 28) (pOf edgeCap (cG 28) (cL 28)) wG28.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG29_cL29_25 : edgeOk2 (kσ (cG 29) (cL 29) wG29.S25) (cG 29) (cL 29) (pOf edgeCap (cG 29) (cL 29)) wG29.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG30_cL30_25 : edgeOk2 (kσ (cG 30) (cL 30) wG30.S25) (cG 30) (cL 30) (pOf edgeCap (cG 30) (cL 30)) wG30.S25 dirtyAll = true := by
  decide +kernel
theorem edge_cG31_cL31_25 : edgeOk2 (kσ (cG 31) (cL 31) wG31.S25) (cG 31) (cL 31) (pOf edgeCap (cG 31) (cL 31)) wG31.S25 dirtyAll = true := by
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

end

end ProverAsm.Layout.FillJob.Keccak
