module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Stops
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Stops
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s scan of table `0` (`committed_weights`): the walks (x86-64)

The walks of `ScanCuts` from `slot_weights`' return (`c267`) through table `0`'s scan (`c289` to `c414`), with the checks of their leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). A leaf whose
cut drops a born region (a block of the run the walk wrote) is checked without that region's range,
which the step covers by the region's bytes being born. A leaf at a stop site, or at a cut its
conditions contradict (a growth from capacity `0`, a count of `0` in phase `b`), has no check.

The leaves' facts (`w…_ok`): a leaf at a cut writes the frame below the first claim's `mu`
(`limMu`) and, from a push's or a first block's cut, region `9`; a call's leaf has RSP `8` into the
frame, its arguments, and writes the frame below `mu`; a stop's leaf has RSP `16` into the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w267s := run code jt (scanIs ++ stopSites) c267.i c267.S
sym_walk w289s := run code jt (scanIs ++ stopSites) c289.i c289.S
sym_walk w298s := run code jt (scanIs ++ stopSites) c298.i c298.S
sym_walk w317s := run code jt (scanIs ++ stopSites) c317.i c317.S
sym_walk w319s := run code jt (scanIs ++ stopSites) c319.i c319.S
sym_walk w347s := run code jt (scanIs ++ stopSites) c347.i c347.S
sym_walk w361s := run code jt (scanIs ++ stopSites) c361.i c361.S
sym_walk w337s := run code jt (scanIs ++ stopSites) c337.i c337.S
sym_walk w414s := run code jt (scanIs ++ stopSites) c414.i c414.S
sym_walk w398s := run code jt (scanIs ++ stopSites) c398.i c398.S

end

/-! ## The leaves' facts -/

public section

theorem w267_ok : writesWithin w267s.S0 limMu = true ∧ writesWithin w267s.S1 limMu = true ∧
    writesWithin w267s.S2 limMu = true := by
  heavy_decide

/-- Into a table's first slot: RDX `40` into table `1`'s weights (`S0`) or table `0`'s (`S2`). -/
theorem w267_regs : w267s.S0.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) ∧
    w267s.S2.reg .rdx = some (.bin .add .W64 (.var 61) (.lit 40)) := by
  heavy_decide

theorem w289_ok : w289s.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w289s.S1 limMu = true := by
  heavy_decide

/-- `malloc(32)` at `S0` and `S5`; cuts at `S1` to `S4`. -/
theorem w298_ok : w298s.S0.reg .rsp = some (.ptr 0 8) ∧ w298s.S0.reg .rdi = some (.lit 32) ∧
    writesWithin w298s.S0 lim0 = true ∧ writesWithin w298s.S0 limMu = true ∧
    writesWithin w298s.S1 limMu = true ∧ writesWithin w298s.S2 limMu = true ∧
    writesWithin w298s.S3 limMu = true ∧ writesWithin w298s.S4 limMu = true ∧
    w298s.S5.reg .rsp = some (.ptr 0 8) ∧ w298s.S5.reg .rdi = some (.lit 32) ∧
    writesWithin w298s.S5 lim0 = true ∧ writesWithin w298s.S5 limMu = true ∧
    w298s.S1.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w298s.S1.reg .rdx = some (.ptr 9 1576) ∧
    w298s.S4.reg .rsi = some (.bin .add .W64 (.var 66) (.lit 48)) ∧
    w298s.S2.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) := by
  heavy_decide

theorem w317_ok : w317s.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w317s.S1 limMu = true := by
  heavy_decide

/-- The first slot's push writes the block (region `9`). -/
theorem w319_ok : writesWithin w319s.S0 (limMu ++ [(9, 0, 32)]) = true ∧
    writesWithin w319s.S1 (limMu ++ [(9, 0, 32)]) = true ∧
    writesWithin w319s.S2 (limMu ++ [(9, 0, 32)]) = true ∧
    (∀ t < 8, findWrite 9 (0 + t) w319s.S0.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w319s.S1.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w319s.S2.mem = some (.var 64, t)) ∧
    w319s.S1.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) ∧
    w319s.S2.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w319s.S2.reg .rcx = some (slotRcx 61 64) := by
  heavy_decide

theorem w347_ok : w347s.S0.reg .rsp = some (.ptr 0 16) ∧ w347s.S1.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w347s.S2 limMu = true := by
  heavy_decide

/-- The leaves `0` to `9` are the states `S0` to `S9`; leaf `10` (a stop) is `S10`; leaves `11`,
`12` are `S2`, `S3`. `realloc(103, 8 · growCap 104)` through the GOT at `S3`; stops at `S1`, `S10`;
`S2` and `S7` contradict phase `b` (capacity `0`, count `0`). -/
theorem w361_ok : writesWithin w361s.S0 limMu = true ∧ w361s.S1.reg .rsp = some (.ptr 0 16) ∧
    w361s.S3.reg .rsp = some (.ptr 0 8) ∧ w361s.S3.reg .rdi = some (.var 103) ∧
    w361s.S3.reg .rcx = some (growCap (.var 104)) ∧
    w361s.S3.reg .rsi = some (.bin .mul .W64 (growCap (.var 104)) (.lit 8)) ∧
    writesWithin w361s.S3 lim0 = true ∧ writesWithin w361s.S3 limMu = true ∧
    writesWithin w361s.S4 limMu = true ∧ writesWithin w361s.S5 limMu = true ∧
    writesWithin w361s.S6 limMu = true ∧ writesWithin w361s.S8 limMu = true ∧
    writesWithin w361s.S9 limMu = true ∧ w361s.S10.reg .rsp = some (.ptr 0 16) := by
  heavy_decide

/-- The push writes the entry (region `9`); `S1` contradicts the count's bound. -/
theorem w337_ok : writesWithin w337s.S0 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w337s.S2 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w337s.S3 (limMu ++ [(9, 0, 8)]) = true := by
  heavy_decide

theorem w414_ok : writesWithin w414s.S0 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w414s.S1 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w414s.S3 (limMu ++ [(9, 0, 8)]) = true := by
  heavy_decide

theorem w398_ok : writesWithin w398s.S0 limMu = true ∧ w398s.S1.reg .rsp = some (.ptr 0 16) := by
  heavy_decide

/-- Phase `b`'s leaves' registers: the next slot (R12 `64 + 1`, RCX into it), table `1`'s first
slot (RDX `54 + 40`), the inner loop's next offset (RDX `66 + 48`), the count after a push (R13
`67 + 1`) and the `Vec`'s buffer (R14 `103`). -/
theorem w361_regs :
    w361s.S4.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w361s.S4.reg .rcx = some (.ptr 9 1576) ∧
    w361s.S5.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) ∧
    w361s.S6.reg .r13 = some (.var 67) ∧ w361s.S6.reg .r14 = some (.var 103) ∧
    w361s.S8.reg .rdx = some (.bin .add .W64 (.var 66) (.lit 48)) := by
  heavy_decide

theorem w337_regs :
    w337s.S0.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) ∧
    w337s.S0.reg .r14 = some (.var 103) ∧
    w337s.S2.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) ∧
    w337s.S2.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) ∧
    w337s.S3.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w337s.S3.reg .rcx = some (slotRcxB 61 64) ∧
    w337s.S3.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) := by
  heavy_decide

theorem w414_regs :
    w414s.S0.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w414s.S0.reg .rcx = some (slotRcxB 61 64) ∧
    w414s.S0.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) ∧
    w414s.S1.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) ∧
    w414s.S1.reg .r14 = some (.var 103) ∧
    w414s.S3.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)) ∧
    w414s.S3.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)) := by
  heavy_decide

/-- A push's leaves write the slot (ghost `64`) into the entry (region `9`). -/
theorem w337_push :
    (∀ t < 8, findWrite 9 (0 + t) w337s.S0.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w337s.S2.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w337s.S3.mem = some (.var 64, t)) := by
  heavy_decide

theorem w414_push :
    (∀ t < 8, findWrite 9 (0 + t) w414s.S0.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w414s.S1.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w414s.S3.mem = some (.var 64, t)) := by
  heavy_decide

end

public section

theorem e267_457 : edgeOkF 18 (σ457a w267s.S0) c267 c457 8 w267s.S0 (lim0) = true := by heavy_decide
theorem e267_457_cov : (c267.dirty ++ lim0).all (covered (σ457a w267s.S0) [] c267 c457) = true := by
  heavy_decide

theorem e267_702 : edgeOkF 18 σ702a c267 c702 8 w267s.S1 (lim0) = true := by heavy_decide
theorem e267_702_cov : (c267.dirty ++ lim0).all (covered σ702a [] c267 c702) = true := by
  heavy_decide

theorem e267_289 : edgeOkF 18 (σ289a w267s.S2) c267 c289 8 w267s.S2 (lim0) = true := by heavy_decide
theorem e267_289_cov : (c267.dirty ++ lim0).all (covered (σ289a w267s.S2) [] c267 c289) = true := by
  heavy_decide

theorem e289_298 : edgeOkF 18 [(66, .lit 0)] c289 c298 10 w289s.S1 (lim0) = true := by heavy_decide
theorem e289_298_cov : (c289.dirty ++ lim0).all (covered [(66, .lit 0)] [] c289 c298) = true := by
  heavy_decide

theorem e298_317a : callOk2 [] [(.rax, 69)] [] c298 c317 9 w298s.S0 lim0 [cstk] [] = true := by
  heavy_decide
theorem e298_317a_cov : (c298.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [(.rax, 69)] []) c298 c317) = true := by
  heavy_decide

theorem e298_317b : callOk2 [] [(.rax, 69)] [] c298 c317 9 w298s.S5 lim0 [cstk] [] = true := by
  heavy_decide
theorem e298_317b_cov : (c298.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [(.rax, 69)] []) c298 c317) = true := by
  heavy_decide

theorem e298_289 : edgeOkF 18 (σnext w298s.S1 .rdx) c298 c289 9 w298s.S1 (lim0) = true := by heavy_decide
theorem e298_289_cov : (c298.dirty ++ lim0).all (covered (σnext w298s.S1 .rdx) [] c298 c289) = true := by
  heavy_decide

theorem e298_457 : edgeOkF 18 (σ457b w298s.S2 (.lit 0) (.lit 8) (.lit 0)) c298 c457 9 w298s.S2 (lim0) = true := by heavy_decide
theorem e298_457_cov : (c298.dirty ++ lim0).all (covered (σ457b w298s.S2 (.lit 0) (.lit 8) (.lit 0)) [] c298 c457) = true := by
  heavy_decide

theorem e298_702 : edgeOkF 18 σ702a c298 c702 8 w298s.S3 (lim0) = true := by heavy_decide
theorem e298_702_cov : (c298.dirty ++ lim0).all (covered σ702a [] c298 c702) = true := by
  heavy_decide

theorem e298_298 : edgeOkF 18 (σj w298s.S4 .rsi) c298 c298 10 w298s.S4 (lim0) = true := by heavy_decide
theorem e298_298_cov : (c298.dirty ++ lim0).all (covered (σj w298s.S4 .rsi) [] c298 c298) = true := by
  heavy_decide

theorem e317_319 : edgeOkF 18 [] c317 c319 9 w317s.S1 (lim0) = true := by heavy_decide
theorem e317_319_cov : (c317.dirty ++ lim0).all (covered [] [] c317 c319) = true := by
  heavy_decide

theorem e319_616 : edgeOkF 18 σ616a c319 c616 8 w319s.S0 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e319_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ616a [] c319 c616) = true := by
  heavy_decide

theorem e319_457 : edgeOkF 18 (σ457b w319s.S1 (.lit 1) (.ptr 9 0) (.lit 4)) c319 c457 9 w319s.S1 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e319_457_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ457b w319s.S1 (.lit 1) (.ptr 9 0) (.lit 4)) [] c319 c457) = true := by
  heavy_decide

theorem e319_347 : edgeOkF 18 (σslot0 w319s.S2 ++ ([(67, .lit 1), (103, .ptr 9 0), (104, .lit 4)] : List (Nat × Sym))) c319 c347 9 w319s.S2 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e319_347_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σslot0 w319s.S2 ++ ([(67, .lit 1), (103, .ptr 9 0), (104, .lit 4)] : List (Nat × Sym))) [] c319 c347) = true := by
  heavy_decide

theorem e347_361 : edgeOkF 18 [(66, .lit 0)] c347 c361 10 w347s.S2 (lim0) = true := by heavy_decide
theorem e347_361_cov : (c347.dirty ++ lim0).all (covered [(66, .lit 0)] [] c347 c361) = true := by
  heavy_decide

theorem e361_337a : edgeOkF 18 σpush0 c361 c337 9 w361s.S0 (lim0) = true := by heavy_decide
theorem e361_337a_cov : (c361.dirty ++ lim0).all (covered σpush0 [] c361 c337) = true := by
  heavy_decide

theorem e361_337b : edgeOkF 18 σpush0 c361 c337 9 w361s.S9 (lim0) = true := by heavy_decide
theorem e361_337b_cov : (c361.dirty ++ lim0).all (covered σpush0 [] c361 c337) = true := by
  heavy_decide

theorem e361_398 : callOk2 (σcap w361s.S3) [(.rax, 77)] [] c361 c398 9 w361s.S3 lim0 [cstk] [] = true := by
  heavy_decide
theorem e361_398_cov : (c361.dirty ++ lim0 ++ [cstk]).all
    (covered (σcap w361s.S3) (exOf [(.rax, 77)] []) c361 c398) = true := by
  heavy_decide

theorem e361_347 : edgeOkF 18 (σnext w361s.S4 .rcx) c361 c347 9 w361s.S4 (lim0) = true := by heavy_decide
theorem e361_347_cov : (c361.dirty ++ lim0).all (covered (σnext w361s.S4 .rcx) [] c361 c347) = true := by
  heavy_decide

theorem e361_457 : edgeOkF 18 (σ457c w361s.S5) c361 c457 9 w361s.S5 (lim0) = true := by heavy_decide
theorem e361_457_cov : (c361.dirty ++ lim0).all (covered (σ457c w361s.S5) [] c361 c457) = true := by
  heavy_decide

theorem e361_616 : edgeOkF 18 (σ616b w361s.S6) c361 c616 8 w361s.S6 (lim0) = true := by heavy_decide
theorem e361_616_cov : (c361.dirty ++ lim0).all (covered (σ616b w361s.S6) [] c361 c616) = true := by
  heavy_decide

theorem e361_361 : edgeOkF 18 (σj w361s.S8 .rdx) c361 c361 10 w361s.S8 (lim0) = true := by heavy_decide
theorem e361_361_cov : (c361.dirty ++ lim0).all (covered (σj w361s.S8 .rdx) [] c361 c361) = true := by
  heavy_decide

theorem e337_616 : edgeOkF 18 (σ616b w337s.S0 ++ [(67, regOf w337s.S0 .r13)]) c337 c616 8 w337s.S0 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e337_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ616b w337s.S0 ++ [(67, regOf w337s.S0 .r13)]) [] c337 c616) = true := by
  heavy_decide

theorem e337_457 : edgeOkF 18 (σ457c w337s.S2 ++ [(67, regOf w337s.S2 .r13)]) c337 c457 9 w337s.S2 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e337_457_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ457c w337s.S2 ++ [(67, regOf w337s.S2 .r13)]) [] c337 c457) = true := by
  heavy_decide

theorem e337_347 : edgeOkF 18 (σslot0 w337s.S3 ++ [(67, regOf w337s.S3 .r13)]) c337 c347 9 w337s.S3 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e337_347_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σslot0 w337s.S3 ++ [(67, regOf w337s.S3 .r13)]) [] c337 c347) = true := by
  heavy_decide

theorem e414_616 : edgeOkF 18 (σ616b w414s.S1 ++ [(67, regOf w414s.S1 .r13)]) c414 c616 8 w414s.S1 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e414_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ616b w414s.S1 ++ [(67, regOf w414s.S1 .r13)]) [] c414 c616) = true := by
  heavy_decide

theorem e414_457 : edgeOkF 18 (σ457c w414s.S3 ++ [(67, regOf w414s.S3 .r13)]) c414 c457 9 w414s.S3 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e414_457_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ457c w414s.S3 ++ [(67, regOf w414s.S3 .r13)]) [] c414 c457) = true := by
  heavy_decide

theorem e414_347 : edgeOkF 18 (σslot0 w414s.S0 ++ [(67, regOf w414s.S0 .r13)]) c414 c347 9 w414s.S0 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e414_347_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σslot0 w414s.S0 ++ [(67, regOf w414s.S0 .r13)]) [] c414 c347) = true := by
  heavy_decide

theorem e398_414 : edgeOkF 18 σ414 c398 c414 9 w398s.S0 (lim0) = true := by heavy_decide
theorem e398_414_cov : (c398.dirty ++ lim0).all (covered σ414 [] c398 c414) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
