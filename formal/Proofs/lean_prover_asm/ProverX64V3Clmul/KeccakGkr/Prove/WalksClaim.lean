module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Div
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the first claim

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the `mu` table (directive `199`) through
`fill_eq_doubling`, the first claim's copies, `eq_table` and the fourth division, to `slot_weights`'
return (directive `267`). With each walk, the checks of its leaves against the cuts they reach
(`edgeOkF`, `callOk2`) and that the cut reached covers the ranges written (`covered`). One module
per stretch keeps a build's memory under its cap; the checks stay with their walks, whose states the
kernel would otherwise unfold again.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w199 := run code jt stopSites c199.i c199.S
sym_walk w207 := run code jt stopSites c207.i c207.S
sym_walk w218 := run code jt stopSites c218.i c218.S
sym_walk w220 := run code jt stopSites c220.i c220.S
sym_walk w227 := run code jt stopSites c227.i c227.S
sym_walk w244 := run code jt ([252] ++ stopSites) c244.i c244.S
sym_walk w253 := run code jt stopSites c253.i c253.S

end

public section

/-- `w199`'s leaves: the stop, `fill_eq_doubling(instance, 4, mu, 16)`. -/
theorem w199_ok : w199.S0.reg .rsp = some (.ptr 0 16) ∧ w199.S1.reg .rsp = some (.ptr 0 8) ∧
    w199.S1.reg .rdi = some (.var 41) ∧ w199.S1.reg .rsi = some (.lit 4) ∧
    w199.S1.reg .rdx = some (.var 47) ∧ w199.S1.reg .rcx = some (.lit 16) ∧
    writesWithin w199.S1 lim0 = true := by
  heavy_decide
/-- The leaves' registers, and the frame's ranges they write: none of the first claim's `mu` from
code offset `1560` (region `0`'s `1576`) on. -/
theorem w207_ok : w207.S0.reg .rsp = some (.ptr 0 8) ∧ w207.S0.reg .rdi = some (.ptr 0 592) ∧
    w207.S0.reg .rsi = some (.ptr 8 24) ∧ w207.S0.reg .rdx = some (.lit 360) ∧
    writesWithin w207.S0 lim0 = true := by
  heavy_decide
theorem w218_ok : w218.S0.reg .rsp = some (.ptr 0 8) ∧ w218.S0.reg .rdi = some (.ptr 8 0) ∧
    writesWithin w218.S0 lim0 = true ∧ writesWithin w218.S0 [(0, 8, 16)] = true := by
  heavy_decide
theorem w220_ok : w220.S0.reg .rsp = some (.ptr 0 8) ∧ w220.S0.reg .rdi = some (.ptr 0 1600) ∧
    w220.S0.reg .rsi = some (.ptr 0 592) ∧ w220.S0.reg .rdx = some (.lit 360) ∧
    writesWithin w220.S0 lim0 = true ∧
    writesWithin w220.S0 [(0, 8, 16), (0, 1576, 1600)] = true := by
  heavy_decide
theorem w227_ok : w227.S0.reg .rsp = some (.ptr 0 8) ∧ w227.S0.reg .rdi = some (.ptr 0 512) ∧
    w227.S0.reg .rsi = some (.var 41) ∧ w227.S0.reg .rdx = some (.var 31) ∧
    writesWithin w227.S0 lim0 = true ∧ writesWithin w227.S0 [(0, 8, 1576)] = true := by
  heavy_decide
theorem w244_ok : w244.S1.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w244.S1 lim0 = true ∧ writesWithin w244.S1 [(0, 8, 1576)] = true := by
  heavy_decide
theorem w253_ok : w253.S0.reg .rsp = some (.ptr 0 8) ∧ w253.S0.reg .rdi = some (.ptr 0 208) ∧
    w253.S0.reg .rsi = some (.var 31) ∧ w253.S0.reg .rdx = some (.var 30) ∧
    w253.S0.reg .rcx = some (.ptr 0 1504) ∧ w253.S0.reg .r8 = some (.lit 1) ∧
    w253.S0.reg .r9 = some (.bin .sub .W64 (.var 56) (.lit 1)) ∧
    writesWithin w253.S0 lim0 = true ∧ writesWithin w253.S0 [(0, 8, 1576)] = true := by
  heavy_decide
/-- `w253`'s writes in the frame: the callee's stack and code offset `456` only. -/
theorem w253_fine : writesWithin w253.S0 [(0, 8, 16), (0, 472, 480)] = true := by heavy_decide
/-- The fourth division, `divl %r9d`. -/
theorem code_252 : WitnessProve.code[252]? = some (divDir .W32 .r9) := by heavy_decide
theorem e207 : callOk2 [] [] [] c199 c207 8 w199.S1 lim0 [cstk] [] = true := by
  heavy_decide
theorem e207_cov :
    (c199.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c199 c207) = true := by
  heavy_decide
theorem e218 : callOk2 σ218 [] [] c207 c218 9 w207.S0 lim0 [cstk, (0, 592, 952)] [] = true := by
  heavy_decide
theorem e218_cov :
    (c207.dirty ++ lim0 ++ [cstk, (0, 592, 952)]).all
      (covered σ218 (exOf [] []) c207 c218) = true := by
  heavy_decide
theorem e220 : callOk2 [] [] [] c218 c220 8 w218.S0 lim0 [cstk, (8, 0, 384)] [] = true := by
  heavy_decide
/-- `c218`'s ranges but the `mu` table's, which `free` takes. -/
theorem e220_cov :
    ([(0, 0, 2008), (3, 0, 288)] ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c218 c220) = true := by
  heavy_decide
theorem c218_dirty : c218.dirty = [(0, 0, 2008), (3, 0, 288), (8, 0, 384)] := rfl
theorem e227 : callOk2 [] [] [] c220 c227 8 w220.S0 lim0 [cstk, (0, 1600, 1960)] [] = true := by
  heavy_decide
theorem e227_cov :
    (c220.dirty ++ lim0 ++ [cstk, (0, 1600, 1960)]).all
      (covered [] (exOf [] []) c220 c227) = true := by
  heavy_decide
theorem e244 : callOk2 [] [] eqRes c227 c244 8 w227.S0 lim0 [cstk, (0, 512, 536)] [] = true := by
  heavy_decide
theorem e244_cov :
    (c227.dirty ++ lim0 ++ [cstk, (0, 512, 536)]).all
      (covered [] (exOf [] eqRes) c227 c244) = true := by
  heavy_decide
theorem e252 : edgeOkF 18 σ252 c244 c252 8 w244.S1 lim0 = true := by heavy_decide
theorem e252_cov : (c244.dirty ++ lim0).all (covered σ252 [] c244 c252) = true := by heavy_decide
theorem e253 : edgeOkF 18 [] c252 c253 8 (afterDivl c252.S) [] = true := by heavy_decide
theorem e253_cov : (c252.dirty ++ []).all (covered [] [] c252 c253) = true := by heavy_decide
theorem e267 : callOk2 [] [] swRes c253 c267 8 w253.S0 lim0 [cstk, (0, 208, 232)] [] = true := by
  heavy_decide
theorem e267_cov :
    (c253.dirty ++ lim0 ++ [cstk, (0, 208, 232)]).all
      (covered [] (exOf [] swRes) c253 c267) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
