module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the accumulators' buffer, its walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1272 := run code jt ([2295, 1345] ++ stopSites) c1272T.i c1272T.S

end

public section

theorem e1272T : edgeOkF 18 σTopo c1272 c1272T0 8 c1272.S [] = true := by decide +kernel
theorem e1272T_cov : (c1272.dirty ++ []).all (covered σTopo [] c1272 c1272T0) = true := by
  decide +kernel

/-- `w1272`'s leaves: `TOPOLOGY`'s initialization, no worker, `posix_memalign`, the size check's
failure. -/
theorem w1272_ok : w1272.S2.reg .rsp = some (.ptr 0 8) ∧ w1272.S2.reg .rdi = some (.ptr 0 1048) ∧
    w1272.S2.reg .rsi = some (.lit 128) ∧ w1272.S2.reg .rdx = some (.bin .shl .W64 topoT (.lit 7)) ∧
    writesWithin w1272.S2 lim0 = true ∧ writesWithin w1272.S2 [(0, 8, 1576)] = true ∧
    w1272.S3.reg .rsp = some (.ptr 0 16) := by
  decide +kernel
theorem e1309 : callOk2 σPm [(.rax, 130)] [(0, 1048, 131)] c1272T c1309 10 w1272.S2 lim0 pmClim [] =
    true := by decide +kernel
theorem e1309_cov : (c1272T.dirty ++ lim0 ++ pmClim).all
    (covered σPm (exOf [(.rax, 130)] [(0, 1048, 131)]) c1272T c1309) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
