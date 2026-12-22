module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks to the `BitFold`s' buffer (x86-64)

The walks of `Disp1Cuts` from the groups built (`c702`) and `malloc`'s return (`c724`) to the
buffer (`c731`), with the checks of their leaves against the cuts they reach.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w702 := run code jt (731 :: stopSites) c702.i c702.S
sym_walk w724 := run code jt (731 :: stopSites) c724.i c724.S
sym_walk w731 := run code jt (745 :: stopSites) c731.i c731.S
sym_walk w745 := run code jt (746 :: stopSites) c745.i c745.S

end


/-! ## The leaves' checks -/

public section

theorem w702_ok : writesWithin w702.S0 limMu = true ∧ writesWithin w702.S0 lim0 = true ∧
    w702.S1.reg .rsp = some (.ptr 0 8) ∧
    w702.S1.reg .rdi = some (.bin .mul .W64 (.var 102) (.lit 56)) ∧
    writesWithin w702.S1 lim0 = true ∧ writesWithin w702.S1 limMu = true ∧
    w702.S2.reg .rsp = some (.ptr 0 16) := by
  heavy_decide
theorem e731z : edgeOkF 18 σ731z c702 c731 8 w702.S0 lim0 = true := by heavy_decide
theorem e731z_cov : (c702.dirty ++ lim0).all (covered σ731z [] c702 c731) = true := by heavy_decide
theorem e724 : callOk2 [] [(.rax, 108)] [] c702 c724 8 w702.S1 lim0 [cstk] [] = true := by
  heavy_decide
theorem e724_cov :
    (c702.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 108)] []) c702 c724) = true := by
  heavy_decide
theorem w724_ok : w724.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w724.S1 limMu = true ∧
    writesWithin w724.S1 lim0 = true := by
  heavy_decide
theorem e731 : edgeOkF 18 σ731 c724 c731 8 w724.S1 lim0 = true := by heavy_decide
theorem e731_cov : (c724.dirty ++ lim0).all (covered σ731 [] c724 c731) = true := by heavy_decide
theorem w731_ok : w731.S0.reg .rsp = some (.ptr 0 8) ∧
    w731.S0.reg .rdi = some (.label ProverX64V3Clmul.Mle.FillTab.inTaskTlsIndex) ∧
    writesWithin w731.S0 lim0 = true ∧ writesWithin w731.S0 limMu = true := by
  heavy_decide
theorem e745 : callOk2 [] [(.rax, 113)] [] c731 c745 8 w731.S0 lim0 [cstk] [] = true := by
  heavy_decide
theorem e745_cov :
    (c731.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 113)] []) c731 c745) = true := by
  heavy_decide
theorem w745_ok : writesWithin w745.S0 limMu = true ∧ writesWithin w745.S0 lim0 = true := by
  heavy_decide
theorem e746 : edgeOkF 18 σ746 c745 c746 8 w745.S0 lim0 = true := by heavy_decide
theorem e746_cov : (c745.dirty ++ lim0).all (covered σ746 [] c745 c746) = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
