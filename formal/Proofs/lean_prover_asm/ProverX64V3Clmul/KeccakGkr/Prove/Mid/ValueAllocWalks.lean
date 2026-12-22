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

theorem e1272T : edgeOkF 18 σTopo c1272 c1272T0 8 c1272.S [] = true := by heavy_decide
theorem e1272T_cov : (c1272.dirty ++ []).all (covered σTopo [] c1272 c1272T0) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
