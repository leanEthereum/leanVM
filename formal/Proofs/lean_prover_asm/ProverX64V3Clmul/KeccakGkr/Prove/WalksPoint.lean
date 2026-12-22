module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the point and the weights' clone

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the point's buffer (directive `104`)
through the point's two copies, the weights' clone and the third division, to the `mu` table's
`malloc` (directive `199`). With each walk, the checks of its leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). One module
per stretch keeps a build's memory under its cap; `w104` and `w125` stop at the blocks of
`do_reserve_and_handle`'s calls (`2137`, `2147`), which the capacity excludes, so that every call
of a walk returns where its cut says; the checks stay with their walks, whose states the
kernel would otherwise unfold again.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w104 := run code jt ([125, 2137] ++ stopSites) c104.i c104.S
sym_walk w124 := run code jt ([125] ++ stopSites) c124.i c124.S
sym_walk w125 := run code jt ([144, 2147] ++ stopSites) c125.i c125.S
sym_walk w143 := run code jt ([144] ++ stopSites) c143.i c143.S
sym_walk w144 := run code jt ([170] ++ stopSites) c144.i c144.S
sym_walk w156 := run code jt ([170] ++ stopSites) c156.i c156.S
sym_walk w163 := run code jt ([170] ++ stopSites) c163.i c163.S
sym_walk w170 := run code jt ([181] ++ stopSites) c170.i c170.S
sym_walk w182 := run code jt stopSites c182.i c182.S

end

public section

/-- `w104`'s `memcpy` of the instance's `n_log - 4` last variables into the point's buffer. -/
theorem w104_call :
    w104.S2.reg .rsp = some (.ptr 0 8) ∧ w104.S2.reg .rdi = some (.var 38) ∧
    w104.S2.reg .rsi = some (.bin .add .W64 (.var 41) (.lit 96)) ∧
    w104.S2.reg .rdx = some (times24 nl4) ∧ writesWithin w104.S2 lim0 = true := by
  heavy_decide
/-- The leaves' writes in the frame, RSP at the stops, the calls' arguments. -/
theorem w104_ok : writesWithin w104.S1 lim0 = true := by heavy_decide
theorem w124_ok : writesWithin w124.S0 lim0 = true := by heavy_decide
theorem w125_ok : writesWithin w125.S1 lim0 = true := by heavy_decide
/-- `w125`'s `memcpy` of the segment after the instance's part. -/
theorem w125_call :
    w125.S2.reg .rsp = some (.ptr 0 8) ∧
    w125.S2.reg .rdi = some (.bin .add .W64 (.var 38)
      (.bin .mul .W64 (.bin .add .W64 nl4 (.bin .mul .W64 nl4 (.lit 2))) (.lit 8))) ∧
    w125.S2.reg .rsi = some (.var 36) ∧ w125.S2.reg .rdx = some (times24 (.var 37)) ∧
    writesWithin w125.S2 lim0 = true := by
  heavy_decide
theorem w143_ok : writesWithin w143.S0 lim0 = true := by heavy_decide
/-- `w144`'s leaves: no weights, or the clone's `malloc` of `24` per weight. -/
theorem w144_ok : writesWithin w144.S0 lim0 = true ∧ w144.S1.reg .rsp = some (.ptr 0 8) ∧
    w144.S1.reg .rdi = some (times24 (.load 4 40 8)) ∧ writesWithin w144.S1 lim0 = true := by
  heavy_decide
/-- `w156`'s leaves: the stop, the clone's `memcpy`. -/
theorem w156_ok : w156.S0.reg .rsp = some (.ptr 0 16) ∧ w156.S1.reg .rsp = some (.ptr 0 8) ∧
    w156.S1.reg .rdi = some (.var 43) ∧ w156.S1.reg .rsi = some (.var 45) ∧
    w156.S1.reg .rdx = some (times24 (.var 44)) ∧ writesWithin w156.S1 lim0 = true := by
  heavy_decide
theorem w163_ok : writesWithin w163.S0 lim0 = true := by heavy_decide
/-- `w170`'s leaves: the division, the two stops, the `mu` table's `malloc`. -/
theorem w170_ok : writesWithin w170.S0 lim0 = true ∧ w170.S1.reg .rsp = some (.ptr 0 16) ∧
    w170.S2.reg .rsp = some (.ptr 0 16) ∧ w170.S3.reg .rsp = some (.ptr 0 8) ∧
    w170.S3.reg .rdi = some (.lit 384) ∧ writesWithin w170.S3 lim0 = true := by
  heavy_decide
/-- `w170`'s leaf at the division: AL `24`, zero-extended. -/
theorem w170_z : isZ24 (regOf w170.S0 .rax) = true := by heavy_decide
/-- `w182`'s leaves: the two stops, the `mu` table's `malloc`. -/
theorem w182_ok : w182.S0.reg .rsp = some (.ptr 0 16) ∧ w182.S1.reg .rsp = some (.ptr 0 16) ∧
    w182.S2.reg .rsp = some (.ptr 0 8) ∧ w182.S2.reg .rdi = some (.lit 384) ∧
    writesWithin w182.S2 lim0 = true := by
  heavy_decide
theorem e125a : edgeOkF 18 [] c104 c125 8 w104.S1 lim0 = true := by heavy_decide
theorem e125a_cov : (c104.dirty ++ lim0).all (covered [] [] c104 c125) = true := by heavy_decide
theorem e124 : callOk2 [] [] [] c104 c124 8 w104.S2 lim0 [cstk] [] = true := by heavy_decide
theorem e124_cov : (c104.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c104 c124) = true := by
  heavy_decide
theorem e125b : edgeOkF 18 [] c124 c125 8 w124.S0 lim0 = true := by heavy_decide
theorem e125b_cov : (c124.dirty ++ lim0).all (covered [] [] c124 c125) = true := by heavy_decide
theorem e144a : edgeOkF 18 [] c125 c144 8 w125.S1 lim0 = true := by heavy_decide
theorem e144a_cov : (c125.dirty ++ lim0).all (covered [] [] c125 c144) = true := by heavy_decide
theorem e143 : callOk2 [] [] [] c125 c143 8 w125.S2 lim0 [cstk] [] = true := by heavy_decide
theorem e143_cov : (c125.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c125 c143) = true := by
  heavy_decide
theorem e144b : edgeOkF 18 [] c143 c144 8 w143.S0 lim0 = true := by heavy_decide
theorem e144b_cov : (c143.dirty ++ lim0).all (covered [] [] c143 c144) = true := by heavy_decide
theorem e170a : edgeOkF 18 [(43, .lit 8), (44, .load 4 40 8)] c144 c170 8 w144.S0 lim0 = true := by
  heavy_decide
theorem e170a_cov :
    (c144.dirty ++ lim0).all (covered [(43, .lit 8), (44, .load 4 40 8)] [] c144 c170) = true := by
  heavy_decide
theorem e156 : callOk2 σ156 [(.rax, 43)] [] c144 c156 8 w144.S1 lim0 [cstk] [] = true := by
  heavy_decide
theorem e156_cov :
    (c144.dirty ++ lim0 ++ [cstk]).all (covered σ156 (exOf [(.rax, 43)] []) c144 c156) = true := by
  heavy_decide
theorem e163 : callOk2 [] [] [] c156 c163 8 w156.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e163_cov : (c156.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c156 c163) = true := by
  heavy_decide
theorem e170b : edgeOkF 18 [] c163 c170 8 w163.S0 lim0 = true := by heavy_decide
theorem e170b_cov : (c163.dirty ++ lim0).all (covered [] [] c163 c170) = true := by heavy_decide
theorem e181 : edgeOkF 18 (σ181 (regOf w170.S0 .rax)) c170 c181 8 w170.S0 lim0 = true := by
  heavy_decide
theorem e181_cov :
    (c170.dirty ++ lim0).all (covered (σ181 (regOf w170.S0 .rax)) [] c170 c181) = true := by
  heavy_decide
theorem e182 : edgeOkF 18 [] c181 c182 8 (afterDivb c181.S 46) [] = true := by heavy_decide
theorem e182_cov : (c181.dirty ++ []).all (covered [] [] c181 c182) = true := by heavy_decide
theorem e199a : callOk2 [] [(.rax, 47)] [] c170 c199 8 w170.S3 lim0 [cstk] [] = true := by
  heavy_decide
theorem e199a_cov :
    (c170.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 47)] []) c170 c199) = true := by
  heavy_decide
theorem e199b : callOk2 [] [(.rax, 47)] [] c182 c199 8 w182.S2 lim0 [cstk] [] = true := by
  heavy_decide
theorem e199b_cov :
    (c182.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 47)] []) c182 c199) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
