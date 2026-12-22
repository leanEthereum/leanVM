module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.TailCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks after `open` (x86-64)

The walks of `TailCuts` from `open`'s return (directive `2046`) through the drops to the return,
with the checks of their leaves against the cuts they reach.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w2046 := run code jt [2049] c2046.i c2046.S
sym_walk w2049 := run code jt [2053] c2049.i c2049.S
sym_walk w2053 := run code jt [2058] c2053.i c2053.S
sym_walk w2058 := run code jt [2063] c2058.i c2058.S
sym_walk w2063 := run code jt [2066] c2063.i c2063.S
sym_walk w2066 := run code jt [2070] c2066.i c2066.S
sym_walk w2070 := run code jt [] c2070.i c2070.S

end

public section

theorem e2049 : callOk2 [] [] [] c2046 c2049 8 w2046.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e2049_cov : (c2046.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2046 c2049) = true := by
  heavy_decide
theorem e2053a : edgeOkF 18 [] c2049 c2053 8 w2049.S0 lim0 = true := by heavy_decide
theorem e2053a_cov : (c2049.dirty ++ lim0).all (covered [] [] c2049 c2053) = true := by heavy_decide
theorem e2053b : callOk2 [] [] [] c2049 c2053 8 w2049.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2053b_cov : (c2049.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2049 c2053) = true := by
  heavy_decide
theorem e2058a : edgeOkF 18 [] c2053 c2058 8 w2053.S0 lim0 = true := by heavy_decide
theorem e2058a_cov : (c2053.dirty ++ lim0).all (covered [] [] c2053 c2058) = true := by heavy_decide
theorem e2058b : callOk2 [] [] [] c2053 c2058 8 w2053.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2058b_cov : (c2053.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2053 c2058) = true := by
  heavy_decide
theorem e2063a : edgeOkF 18 [] c2058 c2063 8 w2058.S0 lim0 = true := by heavy_decide
theorem e2063a_cov : (c2058.dirty ++ lim0).all (covered [] [] c2058 c2063) = true := by heavy_decide
theorem e2063b : callOk2 [] [] [] c2058 c2063 8 w2058.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2063b_cov : (c2058.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2058 c2063) = true := by
  heavy_decide
theorem e2070a : edgeOkF 18 [] c2066 c2070 8 w2066.S0 lim0 = true := by heavy_decide
theorem e2070a_cov : (c2066.dirty ++ lim0).all (covered [] [] c2066 c2070) = true := by heavy_decide
theorem e2070b : callOk2 [] [] [] c2066 c2070 8 w2066.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2070b_cov : (c2066.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2066 c2070) = true := by
  heavy_decide
theorem e2066 : callOk2 [] [] [] c2063 c2066 8 w2063.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e2066_cov : (c2063.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2063 c2066) = true := by
  heavy_decide
theorem x2070 : exitOk 2008 c2070.toCut w2070.S0 (.var 16) lim0 = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
