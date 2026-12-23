module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the copy, the groups and `keccak_f`'s loop

One walk from `cC1`, from each group's cuts `cGr q`, `cM1 q` and `cA q` (`q < 8`), from `cR`, `cK` and `cKr`; their
edges (`edge_A_B_j`) and call edges (`call_A_B`), and the checks of their leaves the steps use
(`Keccak.StepsGroups`). The checks are in the module of the walks, so the kernel reads the walks' states from this
module.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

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
