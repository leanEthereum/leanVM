module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Stops
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Stops
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks0

/-!
# `Witness::prove`'s groups: the walks (x86-64)

The walks of `ScanCuts` through the groups' loops (`c616` to `c673`), with the checks of their leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). A leaf whose
cut drops a born region (a block of the run the walk wrote) is checked without that region's range,
which the step covers by the region's bytes being born. A leaf at a stop site, or at a cut its
conditions contradict (a growth from capacity `0`, a count of `0` in phase `b`), has no check.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w616s := run code jt (scanIs ++ stopSites) c616.i c616.S
sym_walk w632s := run code jt (scanIs ++ stopSites) c632.i c632.S
sym_walk w605s := run code jt (scanIs ++ stopSites) c605.i c605.S
sym_walk w684s := run code jt (scanIs ++ stopSites) c684.i c684.S
sym_walk w699s := run code jt (scanIs ++ stopSites) c699.i c699.S
sym_walk w673s := run code jt (scanIs ++ stopSites) c673.i c673.S

end

public section

theorem e616_605S1 : edgeOkF 18 (σgrp w616s.S1 .r13) c616 c605 8 w616s.S1 (lim0) = true := by heavy_decide
theorem e616_605S1_cov : (c616.dirty ++ lim0).all (covered (σgrp w616s.S1 .r13) [] c616 c605) = true := by
  heavy_decide

theorem e684_673S1 : edgeOkF 18 (σgrp w684s.S1 .r15) c684 c673 8 w684s.S1 (lim0) = true := by heavy_decide
theorem e684_673S1_cov : (c684.dirty ++ lim0).all (covered (σgrp w684s.S1 .r15) [] c684 c673) = true := by
  heavy_decide

theorem e616_605S4 : edgeOkF 18 (σgrp w616s.S4 .r13) c616 c605 8 w616s.S4 (lim0) = true := by heavy_decide
theorem e616_605S4_cov : (c616.dirty ++ lim0).all (covered (σgrp w616s.S4 .r13) [] c616 c605) = true := by
  heavy_decide

theorem e684_673S4 : edgeOkF 18 (σgrp w684s.S4 .r15) c684 c673 8 w684s.S4 (lim0) = true := by heavy_decide
theorem e684_673S4_cov : (c684.dirty ++ lim0).all (covered (σgrp w684s.S4 .r15) [] c684 c673) = true := by
  heavy_decide

theorem e616_632S2 : callOk2 (σgrow w616s.S2 .r13) [] [(0, 104, 100), (0, 112, 101)] c616 c632 8 w616s.S2 lim0 [cstk, (0, 104, 120)] [] = true := by
  heavy_decide
theorem e616_632S2_cov : (c616.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
    (covered (σgrow w616s.S2 .r13) (exOf [] [(0, 104, 100), (0, 112, 101)]) c616 c632) = true := by
  heavy_decide

theorem e684_699S2 : callOk2 (σgrow w684s.S2 .r15) [] [(0, 104, 100), (0, 112, 101)] c684 c699 8 w684s.S2 lim0 [cstk, (0, 104, 120)] [] = true := by
  heavy_decide
theorem e684_699S2_cov : (c684.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
    (covered (σgrow w684s.S2 .r15) (exOf [] [(0, 104, 100), (0, 112, 101)]) c684 c699) = true := by
  heavy_decide

theorem e616_632S5 : callOk2 (σgrow w616s.S5 .r13) [] [(0, 104, 100), (0, 112, 101)] c616 c632 8 w616s.S5 lim0 [cstk, (0, 104, 120)] [] = true := by
  heavy_decide
theorem e616_632S5_cov : (c616.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
    (covered (σgrow w616s.S5 .r13) (exOf [] [(0, 104, 100), (0, 112, 101)]) c616 c632) = true := by
  heavy_decide

theorem e684_699S5 : callOk2 (σgrow w684s.S5 .r15) [] [(0, 104, 100), (0, 112, 101)] c684 c699 8 w684s.S5 lim0 [cstk, (0, 104, 120)] [] = true := by
  heavy_decide
theorem e684_699S5_cov : (c684.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
    (covered (σgrow w684s.S5 .r15) (exOf [] [(0, 104, 100), (0, 112, 101)]) c684 c699) = true := by
  heavy_decide

theorem e632_605 : edgeOkF 18 [(74, grpAt)] c632 c605 8 w632s.S0 (lim0) = true := by heavy_decide
theorem e632_605_cov : (c632.dirty ++ lim0).all (covered [(74, grpAt)] [] c632 c605) = true := by
  heavy_decide

theorem e699_673 : edgeOkF 18 [(74, grpAt)] c699 c673 8 w699s.S0 (lim0) = true := by heavy_decide
theorem e699_673_cov : (c699.dirty ++ lim0).all (covered [(74, grpAt)] [] c699 c673) = true := by
  heavy_decide

theorem e605_702 : edgeOkF 18 [(102, regOf w605s.S0 .r14)] c605 c702 8 w605s.S0 ((lim0 ++ [(8, 0, 24)])) = true := by heavy_decide
theorem e605_702_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered [(102, regOf w605s.S0 .r14)] [] c605 c702) = true := by
  heavy_decide

theorem e605_684 : edgeOkF 18 [(102, regOf w605s.S0 .r14), (71, regOf w605s.S1 .r15), (72, regOf w605s.S1 .r13)] c605 c684 8 w605s.S1 ((lim0 ++ [(8, 0, 24)])) = true := by heavy_decide
theorem e605_684_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered [(102, regOf w605s.S0 .r14), (71, regOf w605s.S1 .r15), (72, regOf w605s.S1 .r13)] [] c605 c684) = true := by
  heavy_decide

theorem e605_616 : edgeOkF 18 [(102, regOf w605s.S2 .r12), (72, regOf w605s.S2 .r14)] c605 c616 8 w605s.S2 ((lim0 ++ [(8, 0, 24)])) = true := by heavy_decide
theorem e605_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered [(102, regOf w605s.S2 .r12), (72, regOf w605s.S2 .r14)] [] c605 c616) = true := by
  heavy_decide

theorem e673_702 : edgeOkF 18 [(102, regOf w673s.S0 .r14)] c673 c702 8 w673s.S0 ((lim0 ++ [(8, 0, 24)])) = true := by heavy_decide
theorem e673_702_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered [(102, regOf w673s.S0 .r14)] [] c673 c702) = true := by
  heavy_decide

theorem e673_684 : edgeOkF 18 [(102, regOf w673s.S0 .r14), (72, regOf w673s.S0 .r13)] c673 c684 8 w673s.S0 ((lim0 ++ [(8, 0, 24)])) = true := by heavy_decide
theorem e673_684_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered [(102, regOf w673s.S0 .r14), (72, regOf w673s.S0 .r13)] [] c673 c684) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
