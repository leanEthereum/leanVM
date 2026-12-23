module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: its walks (x86-64)

The walks of `ValueCuts` from `c1239` to the division (`w1239`: `n = 0` panics, a stop; `n >> 32`
selects `divq` at `1250` or `divl` at `1254`), from `divq`'s next directive to `.LBB220_227`
(`w1251`), and from there to `TOPOLOGY`'s read (`w1255`), with each leaf's checks against the cut
it reaches.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1239 := run code jt ([1250, 1254] ++ stopSites) c1239.i c1239.S
sym_walk w1251 := run code jt ([1255] ++ stopSites) c1251.i c1251.S
sym_walk w1255 := run code jt ([1272] ++ stopSites) c1255.i c1255.S

end

public section

/-- `w1239`'s leaves: the stop (`n = 0`), `divq` (`n >> 32` not `0`), `divl`. -/
theorem w1239_ok : w1239.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w1239.S1 lim0 = true ∧
    writesWithin w1239.S1 [(0, 8, 1576)] = true := by
  decide +kernel
/-- The divisions. -/
theorem code_1250 : WitnessProve.code[1250]? = some (divDir .W64 .rdi) := by decide +kernel
theorem code_1254 : WitnessProve.code[1254]? = some (divDir .W32 .rdi) := by decide +kernel
theorem e1250 : edgeOkF 18 σDiv c1239 c1250 8 w1239.S1 lim0 = true := by decide +kernel
theorem e1250_cov : (c1239.dirty ++ lim0).all (covered σDiv [] c1239 c1250) = true := by
  decide +kernel
theorem e1254 : edgeOkF 18 σDiv c1239 c1254 8 w1239.S1 lim0 = true := by decide +kernel
theorem e1254_cov : (c1239.dirty ++ lim0).all (covered σDiv [] c1239 c1254) = true := by
  decide +kernel
/-- The divisions' edges. -/
theorem e1251 : edgeOkF 18 [] c1250 c1251 8 (afterDiv c1250.S) [] = true := by decide +kernel
theorem e1251_cov : (c1250.dirty ++ []).all (covered [] [] c1250 c1251) = true := by decide +kernel
theorem e1255d : edgeOkF 18 [] c1254 c1255 8 (afterDiv c1254.S) [] = true := by decide +kernel
theorem e1255d_cov : (c1254.dirty ++ []).all (covered [] [] c1254 c1255) = true := by decide +kernel
/-- `w1251`: the jump. -/
theorem w1251_ok : writesWithin w1251.S0 lim0 = true ∧
    writesWithin w1251.S0 [(0, 8, 1576)] = true := by decide +kernel
theorem e1255 : edgeOkF 18 [] c1251 c1255 8 w1251.S0 lim0 = true := by decide +kernel
theorem e1255_cov : (c1251.dirty ++ lim0).all (covered [] [] c1251 c1255) = true := by decide +kernel
/-- `w1255`: the closures. -/
theorem w1255_ok : writesWithin w1255.S0 lim0 = true ∧
    writesWithin w1255.S0 [(0, 8, 1576)] = true := by decide +kernel
theorem e1272 : edgeOkF 18 [] c1255 c1272 8 w1255.S0 lim0 = true := by decide +kernel
theorem e1272_cov : (c1255.dirty ++ lim0).all (covered [] [] c1255 c1272) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
