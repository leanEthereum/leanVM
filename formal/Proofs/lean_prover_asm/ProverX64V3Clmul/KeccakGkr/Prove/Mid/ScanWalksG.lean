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
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts

/-!
# `Witness::prove`'s groups: the walks (x86-64)

The walks of `ScanCuts` through the groups' loops (`c616` to `c673`), with the checks of their leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). A leaf whose
cut drops a born region (a block of the run the walk wrote) is checked without that region's range,
which the step covers by the region's bytes being born. A leaf at a stop site, or at a cut its
conditions contradict (a growth from capacity `0`, a count of `0` in phase `b`), has no check.

The leaves' facts (`w616_ok` to `w673_ok`): every leaf writes the frame below the first claim's
`mu` (`limMu`), and a push's walk (`w605s`, `w673s`) the pushed group too (`limG`); RSP at a stop
(the slice's bounds check, `2086`) and at `grow_one`'s call, whose argument RDI is `&groups`
(code `88`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

/-- The code's group size before its cap at `8`: `2^63 >>> clz n`, `n` the slots left (ghost `71`;
`lzcnt`, `shrx`). -/
@[expose] public def sizeS : Sym :=
  .bin .shr .W64 (.lit 9223372036854775808) (.un .clz .W64 (.var 71))

/-- A group's push writes: the frame below `mu` and the pushed entry (region `8`, `24` bytes). -/
@[expose] public def limG : List (Nat × Nat × Nat) := limMu ++ [(8, 0, 24)]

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


/-! ## The leaves' facts -/

theorem w616_ok : w616s.S0.reg .rsp = some (.ptr 0 16) ∧ w616s.S3.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w616s.S1 limMu = true ∧ writesWithin w616s.S1 lim0 = true ∧
    writesWithin w616s.S4 limMu = true ∧ writesWithin w616s.S4 lim0 = true ∧
    w616s.S2.reg .rsp = some (.ptr 0 8) ∧ w616s.S2.reg .rdi = some (.ptr 0 104) ∧
    writesWithin w616s.S2 limMu = true ∧ writesWithin w616s.S2 lim0 = true ∧
    w616s.S5.reg .rsp = some (.ptr 0 8) ∧ w616s.S5.reg .rdi = some (.ptr 0 104) ∧
    writesWithin w616s.S5 limMu = true ∧ writesWithin w616s.S5 lim0 = true := by
  heavy_decide

theorem w684_ok : w684s.S0.reg .rsp = some (.ptr 0 16) ∧ w684s.S3.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w684s.S1 limMu = true ∧ writesWithin w684s.S1 lim0 = true ∧
    writesWithin w684s.S4 limMu = true ∧ writesWithin w684s.S4 lim0 = true ∧
    w684s.S2.reg .rsp = some (.ptr 0 8) ∧ w684s.S2.reg .rdi = some (.ptr 0 104) ∧
    writesWithin w684s.S2 limMu = true ∧ writesWithin w684s.S2 lim0 = true ∧
    w684s.S5.reg .rsp = some (.ptr 0 8) ∧ w684s.S5.reg .rdi = some (.ptr 0 104) ∧
    writesWithin w684s.S5 limMu = true ∧ writesWithin w684s.S5 lim0 = true := by
  heavy_decide

/-- The groups' loops' leaves at a push or `grow_one`: RBP the size (`sizeS`, or `8`), `r` the slots
left after the group; at `grow_one`'s call the `Vec`'s capacity and buffer (code `88`) not written. -/
theorem w616_regs :
    w616s.S1.reg .rbp = some sizeS ∧ w616s.S1.reg .r13 = some (.bin .sub .W64 (.var 71) sizeS) ∧
    w616s.S2.reg .rbp = some sizeS ∧ w616s.S2.reg .r13 = some (.bin .sub .W64 (.var 71) sizeS) ∧
    w616s.S4.reg .rbp = some (.lit 8) ∧ w616s.S4.reg .r13 = some (.bin .sub .W64 (.var 71) (.lit 8)) ∧
    w616s.S5.reg .rbp = some (.lit 8) ∧ w616s.S5.reg .r13 = some (.bin .sub .W64 (.var 71) (.lit 8)) ∧
    (∀ t < 16, findWrite 0 (104 + t) w616s.S2.mem = none) ∧
    (∀ t < 16, findWrite 0 (104 + t) w616s.S5.mem = none) := by
  heavy_decide

theorem w684_regs :
    w684s.S1.reg .rbp = some sizeS ∧ w684s.S1.reg .r15 = some (.bin .sub .W64 (.var 71) sizeS) ∧
    w684s.S2.reg .rbp = some sizeS ∧ w684s.S2.reg .r15 = some (.bin .sub .W64 (.var 71) sizeS) ∧
    w684s.S4.reg .rbp = some (.lit 8) ∧ w684s.S4.reg .r15 = some (.bin .sub .W64 (.var 71) (.lit 8)) ∧
    w684s.S5.reg .rbp = some (.lit 8) ∧ w684s.S5.reg .r15 = some (.bin .sub .W64 (.var 71) (.lit 8)) ∧
    (∀ t < 16, findWrite 0 (104 + t) w684s.S2.mem = none) ∧
    (∀ t < 16, findWrite 0 (104 + t) w684s.S5.mem = none) := by
  heavy_decide

/-- A push's leaves: the groups' length `102 + 1`; the next slots from `72 + 8 · 73`, or table `1`'s
(`105`, `70` of them). -/
theorem w605_regs :
    w605s.S0.reg .r14 = some (.bin .add .W64 (.var 102) (.lit 1)) ∧
    w605s.S1.reg .r15 = some (.var 70) ∧ w605s.S1.reg .r13 = some (.var 105) ∧
    w605s.S2.reg .r12 = some (.bin .add .W64 (.var 102) (.lit 1)) ∧
    w605s.S2.reg .r14 = some (.bin .add .W64 (.var 72) (.bin .mul .W64 (.var 73) (.lit 8))) := by
  heavy_decide

theorem w673_regs :
    w673s.S0.reg .r14 = some (.bin .add .W64 (.var 102) (.lit 1)) ∧
    w673s.S0.reg .r13 = some (.bin .add .W64 (.var 72) (.bin .mul .W64 (.var 73) (.lit 8))) := by
  heavy_decide

theorem w632_ok : writesWithin w632s.S0 limMu = true ∧ writesWithin w632s.S0 lim0 = true := by
  heavy_decide

theorem w699_ok : writesWithin w699s.S0 limMu = true ∧ writesWithin w699s.S0 lim0 = true := by
  heavy_decide

/-- A push's leaf writes group `(k, 72, 73)`: the table `k` at `0`, the slice's pointer at `8`
(ghost `72`), its length at `16` (ghost `73`). -/
@[expose] public def PushW (S : SState) (k : Nat) : Bool :=
  (List.range 8).all fun t ↦ decide (findWrite 8 t S.mem = some (.lit k, t)) &&
    decide (findWrite 8 (8 + t) S.mem = some (.var 72, t)) &&
    decide (findWrite 8 (16 + t) S.mem = some (.var 73, t))

theorem w605_ok : writesWithin w605s.S0 limG = true ∧ writesWithin w605s.S1 limG = true ∧
    writesWithin w605s.S2 limG = true ∧ PushW w605s.S0 0 = true ∧ PushW w605s.S1 0 = true ∧
    PushW w605s.S2 0 = true := by
  heavy_decide

/-- `w673s`'s two leaves (to `702` and `684`) share their state `S0`. -/
theorem w673_ok : writesWithin w673s.S0 limG = true ∧ PushW w673s.S0 1 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
