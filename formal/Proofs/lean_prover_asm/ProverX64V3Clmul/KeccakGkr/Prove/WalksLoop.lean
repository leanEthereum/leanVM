module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksTail
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks of the layer loop (x86-64)

The walks of `TailLoopCuts` from the loop's head (directive `1992`) to the cut before `open`'s call
(`c2032`), with the checks of their leaves against the cuts they reach.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1992 := run code jt [2002] c1992.i c1992.S
sym_walk w2002 := run code jt [2006] c2002.i c2002.S
sym_walk w2006 := run code jt [2011, 1990] c2006.i c2006.S
sym_walk w2011 := run code jt [1990] c2011.i c2011.S
sym_walk w1990 := run code jt [1992, 2017] c1990.i c1990.S
sym_walk w2017 := run code jt [2020] c2017.i c2017.S
sym_walk w2020 := run code jt [2032] c2020.i c2020.S

end

public section

/-- `prove_layer`'s writes in the frame: the result (code `576`, `456` bytes); the transcript. -/
@[expose] def climPL : List (Nat × Nat × Nat) := [cstk, (0, 592, 1048), (3, 0, 288)]

/-- `memcpy`'s writes: the claim (code `1032`, `456` bytes). -/
@[expose] def climMC : List (Nat × Nat × Nat) := [cstk, (0, 1048, 1504)]

/-- The step, counted. -/
@[expose] def σstep (S : SState) : List (Nat × Sym) := [(76, regOf S .r15)]

/-- The claim's words after `memcpy`, read back. -/
@[expose] def resMC : List (Nat × Nat × Nat) :=
  [(0, 1048, 70), (0, 1056, 71), (0, 1072, 72), (0, 1080, 73)]

/-- The stack arguments' region at `c2032`. -/
@[expose] def σopen : List (Nat × Sym) := [(75, .ptr 0 (-32))]

theorem e2002 : callOk2 [] [] [] c1992 c2002 8 w1992.S0 lim0 climPL [] = true := by heavy_decide
theorem e2002_cov : (c1992.dirty ++ lim0 ++ climPL).all
    (covered [] (exOf [] []) c1992 c2002) = true := by heavy_decide
theorem e2006a : edgeOkF 18 [] c2002 c2006 8 w2002.S0 lim0 = true := by heavy_decide
theorem e2006a_cov : (c2002.dirty ++ lim0).all (covered [] [] c2002 c2006) = true := by
  heavy_decide
theorem e2006b : callOk2 [] [] [] c2002 c2006 8 w2002.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2006b_cov : (c2002.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2002 c2006) = true := by heavy_decide
theorem e1990a : callOk2 (σstep w2006.S0) [] resMC c2006 c1990 8 w2006.S0 lim0 climMC [] = true := by
  heavy_decide
theorem e1990a_cov : (c2006.dirty ++ lim0 ++ climMC).all
    (covered (σstep w2006.S0) (exOf [] resMC) c2006 c1990) = true := by heavy_decide
theorem e2011 : callOk2 [] [] [] c2006 c2011 8 w2006.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2011_cov : (c2006.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2006 c2011) = true := by heavy_decide
theorem e1990b : callOk2 (σstep w2011.S0) [] resMC c2011 c1990 8 w2011.S0 lim0 climMC [] = true := by
  heavy_decide
theorem e1990b_cov : (c2011.dirty ++ lim0 ++ climMC).all
    (covered (σstep w2011.S0) (exOf [] resMC) c2011 c1990) = true := by heavy_decide
theorem e2017a : edgeOkF 18 [] c1990 c2017 8 w1990.S0 lim0 = true := by heavy_decide
theorem e2017a_cov : (c1990.dirty ++ lim0).all (covered [] [] c1990 c2017) = true := by
  heavy_decide
theorem e2017b : callOk2 [] [] [] c1990 c2017 8 w1990.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e2017b_cov : (c1990.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c1990 c2017) = true := by heavy_decide
theorem e1992 : edgeOkF 18 [] c1990 c1992 8 w1990.S2 lim0 = true := by heavy_decide
theorem e1992_cov : (c1990.dirty ++ lim0).all (covered [] [] c1990 c1992) = true := by
  heavy_decide
theorem e2020 : callOk2 [] [] [] c2017 c2020 8 w2017.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e2020_cov : (c2017.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2017 c2020) = true := by heavy_decide
theorem e2032 : edgeOkF 18 σopen c2020 c2032 8 w2020.S0 lim0 = true := by heavy_decide
theorem e2032_cov : (c2020.dirty ++ lim0).all (covered σopen [] c2020 c2032) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
