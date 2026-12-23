module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the frees after `step_sums` and `block_weights.to_vec()`

The walks of `Mid.FreeCuts` from `IN_TASK` cleared (directive `1153`) to the `AtInstance` stored
(`c1239`), with the checks of their leaves against the cuts they reach. A walk's leaves, in
order:

- `w1153`: no fold (to `1178`), the first fold (to `1165`);
- `w1165`: no tables (to `1171`), `free` of the tables;
- `w1171`: no nibbles and the last fold (to `1178`), no nibbles (to `1165`), `free` of the nibbles;
- `w1177`: the last fold (to `1178`), the next (to `1165`);
- `w1178`, `w1184`, `w1191`, `w1197`: no block, `free` of the block;
- `w1203`: no weight (to `1239`), `malloc(24 len)`;
- `w1215`: `malloc` failed (the stop at `2609`), `memcpy`;
- `w1222`: the stores, to `1239`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

/-- A call's return address, region `0`'s bytes `8` to `16`. -/
@[expose] def cretF : List (Nat × Nat × Nat) := [(0, 8, 16)]

/-- The cuts of the stretch. -/
@[expose] def freeCuts : List Nat := [1165, 1171, 1177, 1178, 1184, 1191, 1197, 1203, 1215, 1222, 1239]

sym_walk w1153 := run code jt (freeCuts ++ stopSites) c1153.i c1153.S
sym_walk w1165 := run code jt (freeCuts ++ stopSites) c1165.i c1165.S
sym_walk w1171 := run code jt (freeCuts ++ stopSites) c1171.i c1171.S
sym_walk w1177 := run code jt (freeCuts ++ stopSites) c1177.i c1177.S
sym_walk w1178 := run code jt (freeCuts ++ stopSites) c1178.i c1178.S
sym_walk w1184 := run code jt (freeCuts ++ stopSites) c1184.i c1184.S
sym_walk w1191 := run code jt (freeCuts ++ stopSites) c1191.i c1191.S
sym_walk w1197 := run code jt (freeCuts ++ stopSites) c1197.i c1197.S
sym_walk w1203 := run code jt (freeCuts ++ stopSites) c1203.i c1203.S
sym_walk w1215 := run code jt (freeCuts ++ stopSites) c1215.i c1215.S
sym_walk w1222 := run code jt (freeCuts ++ stopSites) c1222.i c1222.S

end

public section

/-- The first fold: the cursor (ghost `122`) its address plus `32`, the folds left (`123`), its
region's base (`124`). -/
@[expose] def σ1165a : List (Nat × Sym) :=
  [(122, regOf w1153.S1 .r14), (123, regOf w1153.S1 .r15), (124, .var 108)]

/-- The next fold: `56` bytes on. -/
@[expose] def σ1165c : List (Nat × Sym) :=
  [(122, regOf w1177.S0 .r14), (123, regOf w1177.S0 .r15), (124, .bin .add .W64 (.lit 56) (.var 124))]

/-- The `AtInstance`'s words: `committed_weights`' `Vec` (`84`–`86`), `block_weights`' clone's
capacity and length (`87`, `89`). -/
@[expose] def σ1239 : List (Nat × Sym) :=
  [(84, .var 60), (85, .var 61), (86, .var 62), (87, .var 55), (89, .var 55)]

/-- The loop's ghosts at its two entries, as the code computes them: the first fold's cursor
`108 + 32` and count `102` (`leaq 32(%rbx), %r14`, `1157`); the next's `56` on and one fewer
(`addq $56, %r14`, `decq %r15`, `1162`, `1163`). -/
theorem σ1165_eq : σ1165a = [(122, .bin .add .W64 (.var 108) (.lit 32)), (123, .var 102),
      (124, .var 108)] ∧
    σ1165c = [(122, .bin .add .W64 (.lit 56) (.var 122)), (123, .bin .sub .W64 (.var 123) (.lit 1)),
      (124, .bin .add .W64 (.lit 56) (.var 124))] := by heavy_decide

theorem e1178a : edgeOkF 18 [] c1153 c1178 8 w1153.S0 lim0 = true := by heavy_decide
theorem e1178a_cov : (c1153.dirty ++ lim0).all (covered [] [] c1153 c1178) = true := by heavy_decide
theorem e1165a : edgeOkF 18 σ1165a c1153 c1165 8 w1153.S1 lim0 = true := by heavy_decide
theorem e1165a_cov : (c1153.dirty ++ lim0).all (covered σ1165a [] c1153 c1165) = true := by
  heavy_decide
theorem e1171 : callOk2 [] [] [] c1165 c1171 9 w1165.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1171_cov : (c1165.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1165 c1171) = true := by
  heavy_decide
theorem e1177 : callOk2 [] [] [] c1171 c1177 9 w1171.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1177_cov : (c1171.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1171 c1177) = true := by
  heavy_decide
theorem e1165c : edgeOkF 18 σ1165c c1177 c1165 8 w1177.S0 lim0 = true := by heavy_decide
theorem e1165c_cov : (c1177.dirty ++ lim0).all (covered σ1165c [] c1177 c1165) = true := by
  heavy_decide
theorem e1178c : edgeOkF 18 [] c1177 c1178 8 w1177.S0 lim0 = true := by heavy_decide
theorem e1178c_cov : (c1177.dirty ++ lim0).all (covered [] [] c1177 c1178) = true := by heavy_decide
theorem e1184a : edgeOkF 18 [] c1178 c1184 8 w1178.S0 lim0 = true := by heavy_decide
theorem e1184a_cov : (c1178.dirty ++ lim0).all (covered [] [] c1178 c1184) = true := by heavy_decide
theorem e1184b : callOk2 [] [] [] c1178 c1184 8 w1178.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1184b_cov : (c1178.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1178 c1184) = true := by
  heavy_decide
theorem e1191a : edgeOkF 18 [] c1184 c1191 8 w1184.S0 lim0 = true := by heavy_decide
theorem e1191a_cov : (c1184.dirty ++ lim0).all (covered [] [] c1184 c1191) = true := by heavy_decide
theorem e1191b : callOk2 [] [] [] c1184 c1191 8 w1184.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1191b_cov : (c1184.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1184 c1191) = true := by
  heavy_decide
theorem e1197a : edgeOkF 18 [] c1191 c1197 8 w1191.S0 lim0 = true := by heavy_decide
theorem e1197a_cov : (c1191.dirty ++ lim0).all (covered [] [] c1191 c1197) = true := by heavy_decide
theorem e1197b : callOk2 [] [] [] c1191 c1197 8 w1191.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1197b_cov : (c1191.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1191 c1197) = true := by
  heavy_decide
theorem e1203a : edgeOkF 18 [] c1197 c1203 8 w1197.S0 lim0 = true := by heavy_decide
theorem e1203a_cov : (c1197.dirty ++ lim0).all (covered [] [] c1197 c1203) = true := by heavy_decide
theorem e1203b : callOk2 [] [] [] c1197 c1203 8 w1197.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1203b_cov : (c1197.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1197 c1203) = true := by
  heavy_decide
theorem e1215 : callOk2 [] [(.rax, 88)] [] c1203 c1215 8 w1203.S1 lim0 [cstk] [] = true := by
  heavy_decide
theorem e1215_cov :
    (c1203.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 88)] []) c1203 c1215) = true := by
  heavy_decide
theorem e1222 : callOk2 [] [] [] c1215 c1222 8 w1215.S1 lim0 [cstk] [] = true := by heavy_decide
theorem e1222_cov : (c1215.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1215 c1222) = true := by
  heavy_decide
theorem e1239 : edgeOkF 18 σ1239 c1222 c1239 8 w1222.S0 lim0 = true := by heavy_decide
theorem e1239_cov : (c1222.dirty ++ lim0).all (covered σ1239 [] c1222 c1239) = true := by
  heavy_decide

/-- The leaves' writes in the frame, RSP and the calls' arguments. -/
theorem ww1153 : writesWithin w1153.S0 lim0 = true ∧ writesWithin w1153.S1 lim0 = true := by
  heavy_decide
theorem ww1165 : writesWithin w1165.S0 lim0 = true ∧ writesWithin w1165.S1 lim0 = true ∧
    w1165.S1.reg .rsp = some (.ptr 0 8) ∧ w1165.S1.reg .rdi = some (.load 8 8 8) := by heavy_decide
theorem ww1171 : writesWithin w1171.S0 lim0 = true ∧ writesWithin w1171.S1 lim0 = true ∧ w1171.S1.reg .rsp = some (.ptr 0 8) ∧
    w1171.S1.reg .rdi = some (.load 8 32 8) := by heavy_decide
theorem ww1177 : writesWithin w1177.S0 lim0 = true := by heavy_decide
theorem ww1178 : writesWithin w1178.S0 lim0 = true ∧ writesWithin w1178.S1 lim0 = true ∧
    w1178.S1.reg .rsp = some (.ptr 0 8) ∧ w1178.S1.reg .rdi = some (.var 108) := by heavy_decide
theorem ww1184 : writesWithin w1184.S0 lim0 = true ∧ writesWithin w1184.S1 lim0 = true ∧
    w1184.S1.reg .rsp = some (.ptr 0 8) ∧ w1184.S1.reg .rdi = some (.var 103) := by heavy_decide
theorem ww1191 : writesWithin w1191.S0 lim0 = true ∧ writesWithin w1191.S1 lim0 = true ∧
    w1191.S1.reg .rsp = some (.ptr 0 8) ∧ w1191.S1.reg .rdi = some (.var 105) := by heavy_decide
theorem ww1197 : writesWithin w1197.S0 lim0 = true ∧ writesWithin w1197.S1 lim0 = true ∧
    w1197.S1.reg .rsp = some (.ptr 0 8) ∧ w1197.S1.reg .rdi = some (.var 101) := by heavy_decide
theorem ww1203 : writesWithin w1203.S1 lim0 = true ∧ w1203.S1.reg .rsp = some (.ptr 0 8) ∧
    w1203.S1.reg .rdi = some (times24 (.var 55)) := by heavy_decide
theorem ww1215 : writesWithin w1215.S1 lim0 = true ∧ w1215.S1.reg .rsp = some (.ptr 0 8) ∧
    w1215.S1.reg .rdi = some (.var 88) ∧ w1215.S1.reg .rsi = some (.var 54) ∧
    w1215.S1.reg .rdx = some (times24 (.var 55)) ∧ w1215.S0.reg .rsp = some (.ptr 0 16) := by
  heavy_decide
theorem ww1222 : writesWithin w1222.S0 lim0 = true := by heavy_decide


/-- The leaves that reach a cut write below region `0`'s `1576` (`limMu`), off the first claim's
`mu`. -/
theorem wmuF : writesWithin w1153.S0 limMu = true ∧ writesWithin w1153.S1 limMu = true ∧
    writesWithin w1177.S0 limMu = true ∧ writesWithin w1178.S0 limMu = true ∧
    writesWithin w1184.S0 limMu = true ∧ writesWithin w1191.S0 limMu = true ∧
    writesWithin w1197.S0 limMu = true ∧ writesWithin w1203.S1 limMu = true ∧
    writesWithin w1215.S1 limMu = true ∧ writesWithin w1222.S0 limMu = true := by heavy_decide

/-- The leaves that call `free` write nothing but the return address (`cretF`). -/
theorem wcF : writesWithin w1165.S1 cretF = true ∧ writesWithin w1171.S1 cretF = true ∧
    writesWithin w1178.S1 cretF = true ∧ writesWithin w1184.S1 cretF = true ∧
    writesWithin w1191.S1 cretF = true ∧ writesWithin w1197.S1 cretF = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
