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

sym_walk w2032 := run code jt [2046] c2032.i c2032.S
sym_walk w2046 := run code jt [2049] c2046.i c2046.S
sym_walk w2049 := run code jt [2053] c2049.i c2049.S
sym_walk w2053 := run code jt [2058] c2053.i c2053.S
sym_walk w2058 := run code jt [2063] c2058.i c2058.S
sym_walk w2063 := run code jt [2066] c2063.i c2063.S
sym_walk w2066 := run code jt [2070] c2066.i c2066.S
sym_walk w2070 := run code jt [] c2070.i c2070.S

end

public section

/-- The writes before `open`'s call: the frame (`push %rbp` at its region's first bytes) and the
arguments' region above the return address; the callee's stack the region's first `8` bytes. -/
@[expose] def limO : List (Nat × Nat × Nat) := [(0, 0, 8), (8, 8, 32)]
@[expose] def climO : List (Nat × Nat × Nat) := [(8, 0, 8), cstk, (1, 0, 48), (3, 0, 288)]
theorem e2046 : callOk2 [] [] [] c2032 c2046 8 w2032.S0 limO climO [] = true := by heavy_decide
/-- The ranges of `c2032`'s writes outside the arguments' region (born, dropped at `c2046`) are
covered. -/
theorem e2046_cov : ((c2032.dirty ++ limO ++ climO).filter (·.1 != 8)).all
    (covered [] (exOf [] []) c2032 c2046) = true := by
  heavy_decide
/-- `w2032`'s registers and stack words at `open`'s call: the arguments, the stack arguments in
region `8`, `&at_instance` at the frame's region's first bytes. -/
theorem r2032 : w2032.S0.reg .rsp = some (.ptr 0 (-24)) ∧ w2032.S0.reg .rdi = some (.ptr 1 0) ∧
    w2032.S0.reg .rsi = some (.ptr 3 0) ∧ w2032.S0.reg .rdx = some (.var 31) ∧
    w2032.S0.reg .rcx = some (.var 30) ∧ w2032.S0.reg .r8 = some (.var 2) ∧
    w2032.S0.reg .r9 = some (.var 8) ∧
    (∀ t < 8, findWrite 8 (16 + t) w2032.S0.mem = some (.ptr 0 1048, t)) ∧
    (∀ t < 8, findWrite 8 (24 + t) w2032.S0.mem = some (.ptr 0 208, t)) ∧
    (∀ t < 8, findWrite 0 t w2032.S0.mem = some (.ptr 0 592, t)) := by
  heavy_decide
/-- The ranges of region `8` in `c2032`'s footprint lie in its `32` bytes. -/
theorem r8_ranges : ∀ q ∈ c2032.dirty ++ limO ++ climO, q.1 = 8 → q.2.2 ≤ 32 := by heavy_decide
theorem ww2032 : writesWithin w2032.S0 limO = true := by heavy_decide
theorem e2049 : callOk2 [] [] [] c2046 c2049 8 w2046.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e2049_cov : (c2046.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2046 c2049) = true := by
  heavy_decide
theorem e2053a : edgeOkF 18 [] c2049 c2053 8 w2049.S0 [] = true := by heavy_decide
theorem e2053a_cov : (c2049.dirty ++ []).all (covered [] [] c2049 c2053) = true := by heavy_decide
theorem e2053b : callOk2 [] [] [] c2049 c2053 8 w2049.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2053b_cov : (c2049.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2049 c2053) = true := by
  heavy_decide
theorem e2058a : edgeOkF 18 [] c2053 c2058 8 w2053.S0 [] = true := by heavy_decide
theorem e2058a_cov : (c2053.dirty ++ []).all (covered [] [] c2053 c2058) = true := by heavy_decide
theorem e2058b : callOk2 [] [] [] c2053 c2058 8 w2053.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2058b_cov : (c2053.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2053 c2058) = true := by
  heavy_decide
theorem e2063a : edgeOkF 18 [] c2058 c2063 8 w2058.S0 [] = true := by heavy_decide
theorem e2063a_cov : (c2058.dirty ++ []).all (covered [] [] c2058 c2063) = true := by heavy_decide
theorem e2063b : callOk2 [] [] [] c2058 c2063 8 w2058.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2063b_cov : (c2058.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2058 c2063) = true := by
  heavy_decide
theorem e2070a : edgeOkF 18 [] c2066 c2070 8 w2066.S0 [] = true := by heavy_decide
theorem e2070a_cov : (c2066.dirty ++ []).all (covered [] [] c2066 c2070) = true := by heavy_decide
theorem e2070b : callOk2 [] [] [] c2066 c2070 8 w2066.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2070b_cov : (c2066.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2066 c2070) = true := by
  heavy_decide
theorem e2066 : callOk2 [] [] [] c2063 c2066 8 w2063.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e2066_cov : (c2063.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c2063 c2066) = true := by
  heavy_decide
theorem ww2046 : writesWithin w2046.S0 lim0 = true := by heavy_decide
theorem ww2049 : writesWithin w2049.S1 lim0 = true := by heavy_decide
theorem ww2053 : writesWithin w2053.S1 lim0 = true := by heavy_decide
theorem ww2058 : writesWithin w2058.S1 lim0 = true := by heavy_decide
theorem ww2063 : writesWithin w2063.S0 lim0 = true := by heavy_decide
theorem ww2066 : writesWithin w2066.S1 lim0 = true := by heavy_decide
theorem wa2049 : writesWithin w2049.S0 [] = true := by heavy_decide
theorem wa2053 : writesWithin w2053.S0 [] = true := by heavy_decide
theorem wa2058 : writesWithin w2058.S0 [] = true := by heavy_decide
theorem wa2066 : writesWithin w2066.S0 [] = true := by heavy_decide
theorem r2046 : w2046.S0.reg .rsp = some (.ptr 0 8) ∧ w2046.S0.reg .rdi = some (.ptr 0 104) ∧
    ∀ t < 8, findWrite 0 (104 + t) w2046.S0.mem = none := by heavy_decide
theorem r2049 : w2049.S1.reg .rsp = some (.ptr 0 8) ∧ w2049.S1.reg .rdi = some (.var 71) := by
  heavy_decide
theorem r2053 : w2053.S1.reg .rsp = some (.ptr 0 8) ∧ w2053.S1.reg .rdi = some (.var 73) := by
  heavy_decide
theorem r2058 : w2058.S1.reg .rsp = some (.ptr 0 8) ∧ w2058.S1.reg .rdi = some (.var 38) := by
  heavy_decide
theorem r2063 : w2063.S0.reg .rsp = some (.ptr 0 8) ∧ w2063.S0.reg .rdi = some (.var 43) := by
  heavy_decide
theorem r2066 : w2066.S1.reg .rsp = some (.ptr 0 8) ∧ w2066.S1.reg .rdi = some (.var 36) := by
  heavy_decide
theorem x2070 : exitOk 2008 c2070.toCut w2070.S0 (.var 16) [] = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
