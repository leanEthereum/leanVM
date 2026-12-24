module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCuts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `step_sums`' sums buffer and job: the walks (x86-64)

The walks of `SumsCuts`, with each leaf's checks against the cut it reaches:

- `w883` from the `BitFold`s built: `48 n = 0` (`.LBB220_169`, `957`, infeasible), `malloc(48 n)`
  (to `c903`), the overflow's `handle_error` (`896`, a stop);
- `w903` from `malloc`'s return: null (`handle_error` at `896`), `n < 2` (`.LBB220_170`, `964`,
  infeasible), to `c910X0`;
- `w910` from `c910`: `memset` (to `c919`);
- `w919` from `memset`'s return to the last entry's stores (`c970`);
- `w970` from there: `n = 0` (`.LBB220_381`, `2254`, infeasible), `divl` (`c1006`),
  `divq` (`c1000`); its writes in the frame and in region `8`, the last entry;
- the divisions' edges (`afterDiv`), and `w1001`, `w1007` from them to the head (`c1018`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w883 := run code jt (957 :: stopSites) c883.i c883.S
sym_walk w903 := run code jt ([910, 964] ++ stopSites) c903.i c903.S
sym_walk w910 := run code jt stopSites c910.i c910.S
sym_walk w919 := run code jt (970 :: stopSites) c919.i c919.S
sym_walk w970 := run code jt ([1000, 1006, 2254] ++ stopSites) c970.i c970.S
sym_walk w1001 := run code jt (1018 :: stopSites) c1001.i c1001.S
sym_walk w1007 := run code jt (1018 :: stopSites) c1007.i c1007.S

end

/-! ## The leaves' checks -/

@[expose] public section

/-- The frame below the first claim's `mu`, and the last entry. -/
def limL : List (Nat × Nat × Nat) := [(0, 8, 2008), (8, 0, 48)]
def limMuL : List (Nat × Nat × Nat) := [(0, 8, 1576), (8, 0, 48)]

end

public section

/-- `w883`: the overflow's stop, `malloc`'s call. -/
theorem w883_stop : w883.S2.reg .rsp = some (.ptr 0 16) := by heavy_decide
theorem w883_call : w883.S1.reg .rsp = some (.ptr 0 8) ∧ w883.S1.reg .rdi = some n48S ∧
    writesWithin w883.S1 lim0 = true ∧ writesWithin w883.S1 [(0, 8, 1576)] = true := by
  heavy_decide
theorem e903 : callOk2 [] [(.rax, 82)] [] c883 c903 8 w883.S1 lim0 [cstk] [] = true := by
  heavy_decide
theorem e903_cov :
    (c883.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 82)] []) c883 c903) = true := by
  heavy_decide

/-- `w903`: the null buffer's stop, `n < 2`, to `c910X0`. -/
theorem w903_ok : w903.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w903.S1 lim0 = true ∧
    writesWithin w903.S1 [(0, 8, 1576)] = true := by
  heavy_decide
theorem e910 : edgeOkF 18 σ910 c903 c910X0 8 w903.S1 lim0 = true := by heavy_decide
theorem e910_cov : (c903.dirty ++ lim0).all (covered σ910 [] c903 c910X0) = true := by
  heavy_decide

/-- `w910`: `memset`'s call. -/
theorem w910_call : w910.S0.reg .rsp = some (.ptr 0 8) ∧ w910.S0.reg .rdi = some (.var 82) ∧
    w910.S0.reg .rsi = some (.lit 0) ∧
    w910.S0.reg .rdx = some (.bin .add .W64 n48S (.lit 18446744073709551568)) ∧
    writesWithin w910.S0 lim0 = true ∧ writesWithin w910.S0 [(0, 8, 1576)] = true := by
  heavy_decide
theorem e919 : callOk2 [] [] [] c910 c919 8 w910.S0 lim0 [cstk] [] = true := by heavy_decide
theorem e919_cov :
    (c910.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c910 c919) = true := by
  heavy_decide

/-- `w919`: the registers back, to the last entry's stores. -/
theorem w919_ok : writesWithin w919.S0 lim0 = true ∧
    writesWithin w919.S0 [(0, 8, 1576)] = true := by heavy_decide
theorem e970 : edgeOkF 18 σ970 c919 c970 8 w919.S0 lim0 = true := by heavy_decide
theorem e970_cov : (c919.dirty ++ lim0).all (covered σ970 [] c919 c970) = true := by
  heavy_decide

/-- `w970`: the last entry's stores, the closure, the slice; to the division. -/
theorem w970_w : writesWithin w970.S1 limL = true ∧ writesWithin w970.S1 limMuL = true ∧
    writesWithin w970.S2 limL = true ∧ writesWithin w970.S2 limMuL = true := by heavy_decide
/-- The last entry's `48` bytes: zero. -/
theorem w970_last :
    (List.range 48).all (fun i ↦ decide (findWrite 8 i w970.S1.mem = some (.lit 0, i % 8))) = true ∧
    (List.range 48).all (fun i ↦ decide (findWrite 8 i w970.S2.mem = some (.lit 0, i % 8))) = true := by
  heavy_decide
/-- `n = 0`'s leaf: RAX `n`, the test. -/
theorem w970_n0 : w970.S0.reg .rsp = some (.ptr 0 16) := by heavy_decide
theorem e1000 : edgeOkF 18 σDiv2 c970 c1000 8 w970.S2 limL = true := by heavy_decide
theorem e1000_cov : (c970.dirty ++ lim0).all (covered σDiv2 [] c970 c1000) = true := by
  heavy_decide
theorem e1006 : edgeOkF 18 σDiv2 c970 c1006 8 w970.S1 limL = true := by heavy_decide
theorem e1006_cov : (c970.dirty ++ lim0).all (covered σDiv2 [] c970 c1006) = true := by
  heavy_decide

/-- The divisions. -/
theorem code_1000 : WitnessProve.code[1000]? = some (divDir .W64 .rcx) := by heavy_decide
theorem code_1006 : WitnessProve.code[1006]? = some (divDir .W32 .rcx) := by heavy_decide
theorem e1001 : edgeOkF 18 [] c1000 c1001 8 (afterDiv c1000.S) [] = true := by heavy_decide
theorem e1001_cov : (c1000.dirty ++ []).all (covered [] [] c1000 c1001) = true := by heavy_decide
theorem e1007 : edgeOkF 18 [] c1006 c1007 8 (afterDiv c1006.S) [] = true := by heavy_decide
theorem e1007_cov : (c1006.dirty ++ []).all (covered [] [] c1006 c1007) = true := by heavy_decide

/-- `w1001`, `w1007`: the task count, `n`, `pr` and `data`; to the head. -/
theorem w1001_ok : writesWithin w1001.S0 lim0 = true ∧
    writesWithin w1001.S0 [(0, 8, 1576)] = true := by heavy_decide
theorem e1018q : edgeOkF 18 σ1018q c1001 c1018 8 w1001.S0 lim0 = true := by heavy_decide
theorem e1018q_cov : (c1001.dirty ++ lim0).all (covered σ1018q [] c1001 c1018) = true := by
  heavy_decide
theorem w1007_ok : writesWithin w1007.S0 lim0 = true ∧
    writesWithin w1007.S0 [(0, 8, 1576)] = true := by heavy_decide
theorem e1018l : edgeOkF 18 σ1018l c1007 c1018 8 w1007.S0 lim0 = true := by heavy_decide
theorem e1018l_cov : (c1007.dirty ++ lim0).all (covered σ1018l [] c1007 c1018) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
