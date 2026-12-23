module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.CutsT
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.E.CutsT
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W6
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Table

/-!
# `tables`' phase E: the walks of SET's `Table` (`eMC` to `fE`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wETM0 := run code jt cutsET eMC.i eMC.S

sym_walk wETM := run code jt cutsET eTM.i eTM.S

sym_walk wETB := run code jt cutsET eTB.i eTB.S

sym_walk wETS := run code jt cutsET eTS.i eTS.S

sym_walk wETL := run code jt cutsET eTL.i eTL.S

/-! ## `malloc(24 · len)` -/

theorem eMC_regs : wETM0.S1.reg .rsp = some (.ptr 0 0) ∧ wETM0.S1.reg .rdi = some (tabBytes 72) := by
  decide +kernel

/-- **`malloc` for SET's padding**, from `eMC` to `eTM`: the `Flushes` copied to the frame's 440. -/
theorem eMC_call : callOk2 (σTab 72) [(.rax, 48)] [] eMC eTM 10 wETM0.S1 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem eMC_cov : (eMC.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP (σTab 72) (exOf [(.rax, 48)] []) eMC eTM 10) =
    true := by
  decide +kernel

theorem eMC_moves : movedW wETM0.S1 56 56 3 = true ∧ movedW wETM0.S1 88 440 6 = true ∧
    (tsE.all fun q => untouched wETM0.S1 0 q.1 104) = true := by
  decide +kernel

/-! ## The null test, `memset`, the last element -/

theorem eTM_edge : edgeOk2 [] eTM eTB 10 wETM.S1 [] = true := by decide +kernel

theorem eTM_within : writesWithin wETM.S1 [] = true := by decide +kernel

theorem eTM_cov : (eTM.dirty ++ []).all (coveredP [] [] eTM eTB 10) = true := by decide +kernel

theorem eTB_regs : wETB.S1.reg .rsp = some (.ptr 0 0) ∧ wETB.S1.reg .rdi = some (.var 48) ∧
    wETB.S1.reg .rsi = some (.lit 0) ∧
    wETB.S1.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 18446744073709551592)) := by
  decide +kernel

theorem eTB_call : callOk2 [] [] [] eTB eTS 10 wETB.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eTB_cov : (eTB.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [] []) eTB eTS) = true := by
  decide +kernel

/-- SET's records after the `Flushes`' move: the three `Table`s, the columns at 56, the `Flushes` at 440. -/
def recsET : List (Nat × Nat) := [(1176, 104), (1032, 104), (1832, 104), (56, 24), (440, 48)]

theorem eTB_writes : (recsET.all fun q => untouched wETB.S1 0 q.1 q.2) = true := by
  decide +kernel

theorem eTS_edge : edgeOk2 [(55, lastAt)] eTS eTL 10 wETS.S0 [] = true := by decide +kernel

theorem eTS_within : writesWithin wETS.S0 [] = true := by decide +kernel

theorem eTS_cov : (eTS.dirty ++ []).all (covered [(55, lastAt)] [] eTS eTL) = true := by decide +kernel

/-! ## The `Table` at the frame's 920 -/

theorem eTL_edge : edgeOk2 [] eTL fE 10 wETL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem eTL_within : writesWithin wETL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem eTL_cov : (eTL.dirty ++ [(0, 0, 2064), (10, 0, 24)]).all (coveredP [] [] eTL fE 10) = true := by
  decide +kernel

/-- The leaf's words: the columns and the `Flushes` copied, the padding's header, the opcode, the last element. -/
theorem eTL_words : copied wETL.S0 0 920 0 56 3 = true ∧ copied wETL.S0 0 968 0 440 6 = true ∧
    ([(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit 2)].all fun w => wrote wETL.S0 0 (920 + w.1) w.2) =
      true ∧ ((List.range 3).all fun j => wrote wETL.S0 10 (8 * j) (.lit 0)) = true ∧
    (tsE.all fun q => untouched wETL.S0 0 q.1 104) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
