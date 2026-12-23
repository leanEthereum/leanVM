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
# `Witness::prove`'s scan of table `1` (`block_weights`): the walks (x86-64)

The walks of `ScanCuts` through table `1`'s scan (`c457` to `c584`), with the checks of their leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). A leaf whose
cut drops a born region (a block of the run the walk wrote) is checked without that region's range,
which the step covers by the region's bytes being born. A leaf at a stop site, or at a cut its
conditions contradict (a growth from capacity `0`, a count of `0` in phase `b`), has no check.

The leaves' facts (`w…_ok`), as `ScanWalks0`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w457s := run code jt (scanIs ++ stopSites) c457.i c457.S
sym_walk w466s := run code jt (scanIs ++ stopSites) c466.i c466.S
sym_walk w489s := run code jt (scanIs ++ stopSites) c489.i c489.S
sym_walk w491s := run code jt (scanIs ++ stopSites) c491.i c491.S
sym_walk w507s := run code jt (scanIs ++ stopSites) c507.i c507.S
sym_walk w523s := run code jt (scanIs ++ stopSites) c523.i c523.S
sym_walk w584s := run code jt (scanIs ++ stopSites) c584.i c584.S
sym_walk w564s := run code jt (scanIs ++ stopSites) c564.i c564.S

end

/-! ## The leaves' facts -/

public section

theorem w457_ok : w457s.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w457s.S1 limMu = true := by
  heavy_decide

/-- `malloc(32)` at `S0` and `S5`; cuts at `S1` to `S4`. -/
theorem w466_ok : w466s.S0.reg .rsp = some (.ptr 0 8) ∧ w466s.S0.reg .rdi = some (.lit 32) ∧
    writesWithin w466s.S0 lim0 = true ∧ writesWithin w466s.S0 limMu = true ∧
    writesWithin w466s.S1 limMu = true ∧ writesWithin w466s.S2 limMu = true ∧
    writesWithin w466s.S3 limMu = true ∧ writesWithin w466s.S4 limMu = true ∧
    w466s.S5.reg .rsp = some (.ptr 0 8) ∧ w466s.S5.reg .rdi = some (.lit 32) ∧
    writesWithin w466s.S5 lim0 = true ∧ writesWithin w466s.S5 limMu = true := by
  heavy_decide

theorem w489_ok : w489s.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w489s.S1 limMu = true := by
  heavy_decide

/-- The first slot's push writes the block (region `9`). -/
theorem w491_ok : writesWithin w491s.S0 (limMu ++ [(9, 0, 32)]) = true ∧
    writesWithin w491s.S1 (limMu ++ [(9, 0, 32)]) = true ∧
    writesWithin w491s.S2 (limMu ++ [(9, 0, 32)]) = true := by
  heavy_decide

theorem w507_ok : w507s.S0.reg .rsp = some (.ptr 0 16) ∧ w507s.S1.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w507s.S2 limMu = true := by
  heavy_decide

/-- The leaves `0` to `9` are the states `S0` to `S9`; leaves `10` to `12` are `S1` to `S3`.
`realloc(105, 8 · growCap 106)` through the GOT at `S3`; stops at `S1`;
`S2` and `S6` contradict phase `b` (capacity `0`, count `0`). -/
theorem w523_ok : writesWithin w523s.S0 limMu = true ∧ w523s.S1.reg .rsp = some (.ptr 0 16) ∧
    w523s.S3.reg .rsp = some (.ptr 0 8) ∧ w523s.S3.reg .rdi = some (.var 105) ∧
    w523s.S3.reg .rcx = some (growCap (.var 106)) ∧
    w523s.S3.reg .rsi = some (.bin .mul .W64 (growCap (.var 106)) (.lit 8)) ∧
    writesWithin w523s.S3 lim0 = true ∧ writesWithin w523s.S3 limMu = true ∧
    writesWithin w523s.S4 limMu = true ∧ writesWithin w523s.S5 limMu = true ∧
    writesWithin w523s.S7 limMu = true ∧ writesWithin w523s.S8 limMu = true ∧
    writesWithin w523s.S9 limMu = true := by
  heavy_decide

/-- The push writes the entry (region `9`); `S2` contradicts the count's bound. -/
theorem w584_ok : writesWithin w584s.S0 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w584s.S1 (limMu ++ [(9, 0, 8)]) = true ∧
    writesWithin w584s.S3 (limMu ++ [(9, 0, 8)]) = true := by
  heavy_decide

theorem w564_ok : writesWithin w564s.S0 limMu = true ∧ w564s.S1.reg .rsp = some (.ptr 0 16) := by
  heavy_decide

/-- Phase `a`'s leaves' registers: the next slot (R14 `64 + 1`, RDX into it), table `0`'s count
and buffer (R13, R14) to its groups, the inner loop's next offset (RSI `66 + 48`). -/
theorem w466_regs :
    w466s.S1.reg .r14 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w466s.S1.reg .rdx = some (.ptr 9 1576) ∧
    w466s.S2.reg .r13 = some (.var 67) ∧ w466s.S2.reg .r14 = some (.var 103) ∧
    w466s.S4.reg .rsi = some (.bin .add .W64 (.var 66) (.lit 48)) := by
  heavy_decide

/-- The first push's leaves: table `0`'s count and buffer (R13, R14), the next slot (R12, RCX). -/
theorem w491_regs :
    w491s.S1.reg .r13 = some (.var 67) ∧ w491s.S1.reg .r14 = some (.var 103) ∧
    w491s.S2.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w491s.S2.reg .rcx = some (slotRcxB 54 64) := by
  heavy_decide

/-- The first push writes the slot (ghost `64`) into the block (region `9`). -/
theorem w491_push :
    (∀ t < 8, findWrite 9 (0 + t) w491s.S0.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w491s.S1.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w491s.S2.mem = some (.var 64, t)) := by
  heavy_decide

/-- Phase `b`'s leaves' registers: the next slot (R12 `64 + 1`, RCX into it), table `0`'s count and
buffer (R13, R14) to its groups, table `1`'s count and buffer (R15, R13) to its groups, the inner
loop's next offset (RDX `66 + 48`). -/
theorem w523_regs :
    w523s.S4.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w523s.S4.reg .rcx = some (.ptr 9 1576) ∧
    w523s.S5.reg .r13 = some (.var 67) ∧ w523s.S5.reg .r14 = some (.var 103) ∧
    w523s.S7.reg .r15 = some (.var 70) ∧ w523s.S7.reg .r13 = some (.var 105) ∧
    w523s.S8.reg .rdx = some (.bin .add .W64 (.var 66) (.lit 48)) := by
  heavy_decide

/-- The push's leaves' registers: the next slot (R12, RCX), the count after the push (R15
`70 + 1`), table `0`'s count and buffer (R13, R14), table `1`'s buffer (R13). -/
theorem w584_regs :
    w584s.S0.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)) ∧
    w584s.S0.reg .rcx = some (slotRcxB 54 64) ∧
    w584s.S0.reg .r15 = some (.bin .add .W64 (.var 70) (.lit 1)) ∧
    w584s.S1.reg .r13 = some (.var 67) ∧ w584s.S1.reg .r14 = some (.var 103) ∧
    w584s.S1.reg .r15 = some (.bin .add .W64 (.var 70) (.lit 1)) ∧
    w584s.S3.reg .r15 = some (.bin .add .W64 (.var 70) (.lit 1)) ∧
    w584s.S3.reg .r13 = some (.var 105) := by
  heavy_decide

/-- The push's leaves write the slot (ghost `64`) into the entry (region `9`). -/
theorem w584_push :
    (∀ t < 8, findWrite 9 (0 + t) w584s.S0.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w584s.S1.mem = some (.var 64, t)) ∧
    (∀ t < 8, findWrite 9 (0 + t) w584s.S3.mem = some (.var 64, t)) := by
  heavy_decide

end

public section

theorem e457_466 : edgeOkF 18 [(66, .lit 0)] c457 c466 10 w457s.S1 (lim0) = true := by heavy_decide
theorem e457_466_cov : (c457.dirty ++ lim0).all (covered [(66, .lit 0)] [] c457 c466) = true := by
  heavy_decide

theorem e466_489a : callOk2 [] [(.rax, 69)] [] c466 c489 9 w466s.S0 lim0 [cstk] [] = true := by
  heavy_decide
theorem e466_489a_cov : (c466.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [(.rax, 69)] []) c466 c489) = true := by
  heavy_decide

theorem e466_489b : callOk2 [] [(.rax, 69)] [] c466 c489 9 w466s.S5 lim0 [cstk] [] = true := by
  heavy_decide
theorem e466_489b_cov : (c466.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [(.rax, 69)] []) c466 c489) = true := by
  heavy_decide

theorem e466_457 : edgeOkF 18 (σnext1 w466s.S1) c466 c457 9 w466s.S1 (lim0) = true := by heavy_decide
theorem e466_457_cov : (c466.dirty ++ lim0).all (covered (σnext1 w466s.S1) [] c466 c457) = true := by
  heavy_decide

theorem e466_616 : edgeOkF 18 (σ616b w466s.S2) c466 c616 8 w466s.S2 (lim0) = true := by heavy_decide
theorem e466_616_cov : (c466.dirty ++ lim0).all (covered (σ616b w466s.S2) [] c466 c616) = true := by
  heavy_decide

theorem e466_702 : edgeOkF 18 σ702b c466 c702 8 w466s.S3 (lim0) = true := by heavy_decide
theorem e466_702_cov : (c466.dirty ++ lim0).all (covered σ702b [] c466 c702) = true := by
  heavy_decide

theorem e466_466 : edgeOkF 18 (σj w466s.S4 .rsi) c466 c466 10 w466s.S4 (lim0) = true := by heavy_decide
theorem e466_466_cov : (c466.dirty ++ lim0).all (covered (σj w466s.S4 .rsi) [] c466 c466) = true := by
  heavy_decide

theorem e489_491 : edgeOkF 18 [] c489 c491 9 w489s.S1 (lim0) = true := by heavy_decide
theorem e489_491_cov : (c489.dirty ++ lim0).all (covered [] [] c489 c491) = true := by
  heavy_decide

theorem e491_684 : edgeOkF 18 σ684a c491 c684 8 w491s.S0 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e491_684_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ684a [] c491 c684) = true := by
  heavy_decide

theorem e491_616 : edgeOkF 18 (σ616c w491s.S1) c491 c616 8 w491s.S1 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e491_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ616c w491s.S1) [] c491 c616) = true := by
  heavy_decide

theorem e491_507 : edgeOkF 18 (σslot0 w491s.S2 ++ ([(70, .lit 1), (105, .ptr 9 0), (106, .lit 4)] : List (Nat × Sym))) c491 c507 9 w491s.S2 ((lim0 ++ [(9, 0, 32)])) = true := by heavy_decide
theorem e491_507_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σslot0 w491s.S2 ++ ([(70, .lit 1), (105, .ptr 9 0), (106, .lit 4)] : List (Nat × Sym))) [] c491 c507) = true := by
  heavy_decide

theorem e507_523 : edgeOkF 18 [(66, .lit 0)] c507 c523 10 w507s.S2 (lim0) = true := by heavy_decide
theorem e507_523_cov : (c507.dirty ++ lim0).all (covered [(66, .lit 0)] [] c507 c523) = true := by
  heavy_decide

theorem e523_584a : edgeOkF 18 σpush1 c523 c584 9 w523s.S0 (lim0) = true := by heavy_decide
theorem e523_584a_cov : (c523.dirty ++ lim0).all (covered σpush1 [] c523 c584) = true := by
  heavy_decide

theorem e523_584b : edgeOkF 18 σpush1 c523 c584 9 w523s.S9 (lim0) = true := by heavy_decide
theorem e523_584b_cov : (c523.dirty ++ lim0).all (covered σpush1 [] c523 c584) = true := by
  heavy_decide

theorem e523_564 : callOk2 (σcap w523s.S3) [(.rax, 77)] [] c523 c564 9 w523s.S3 lim0 [cstk] [] = true := by
  heavy_decide
theorem e523_564_cov : (c523.dirty ++ lim0 ++ [cstk]).all
    (covered (σcap w523s.S3) (exOf [(.rax, 77)] []) c523 c564) = true := by
  heavy_decide

theorem e523_507 : edgeOkF 18 (σslot0 w523s.S4) c523 c507 9 w523s.S4 (lim0) = true := by heavy_decide
theorem e523_507_cov : (c523.dirty ++ lim0).all (covered (σslot0 w523s.S4) [] c523 c507) = true := by
  heavy_decide

theorem e523_616 : edgeOkF 18 (σ616d w523s.S5) c523 c616 8 w523s.S5 (lim0) = true := by heavy_decide
theorem e523_616_cov : (c523.dirty ++ lim0).all (covered (σ616d w523s.S5) [] c523 c616) = true := by
  heavy_decide

theorem e523_684 : edgeOkF 18 (σ684b w523s.S7) c523 c684 8 w523s.S7 (lim0) = true := by heavy_decide
theorem e523_684_cov : (c523.dirty ++ lim0).all (covered (σ684b w523s.S7) [] c523 c684) = true := by
  heavy_decide

theorem e523_523 : edgeOkF 18 (σj w523s.S8 .rdx) c523 c523 10 w523s.S8 (lim0) = true := by heavy_decide
theorem e523_523_cov : (c523.dirty ++ lim0).all (covered (σj w523s.S8 .rdx) [] c523 c523) = true := by
  heavy_decide

theorem e584_507 : edgeOkF 18 (σslot0 w584s.S0 ++ [(70, regOf w584s.S0 .r15)]) c584 c507 9 w584s.S0 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e584_507_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σslot0 w584s.S0 ++ [(70, regOf w584s.S0 .r15)]) [] c584 c507) = true := by
  heavy_decide

theorem e584_616 : edgeOkF 18 (σ616d w584s.S1 ++ [(70, regOf w584s.S1 .r15)]) c584 c616 8 w584s.S1 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e584_616_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ616d w584s.S1 ++ [(70, regOf w584s.S1 .r15)]) [] c584 c616) = true := by
  heavy_decide

theorem e584_684 : edgeOkF 18 (σ684b w584s.S3 ++ [(70, regOf w584s.S3 .r15)]) c584 c684 8 w584s.S3 ((lim0 ++ [(9, 0, 8)])) = true := by heavy_decide
theorem e584_684_cov : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered (σ684b w584s.S3 ++ [(70, regOf w584s.S3 .r15)]) [] c584 c684) = true := by
  heavy_decide

theorem e564_584 : edgeOkF 18 σ584 c564 c584 9 w564s.S0 (lim0) = true := by heavy_decide
theorem e564_584_cov : (c564.dirty ++ lim0).all (covered σ584 [] c564 c584) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
