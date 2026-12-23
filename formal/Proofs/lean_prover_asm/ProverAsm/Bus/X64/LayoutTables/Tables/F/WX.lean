module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsX
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsX
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WV
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Table

/-!
# `tables`' phase F: the walks of DEREF's `Table` (`fDr` to `gF`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFTM0 := run code jt cutsFX fDr.i fDr.S

sym_walk wFTM := run code jt cutsFX fTM.i fTM.S

sym_walk wFTB := run code jt cutsFX fTB.i fTB.S

sym_walk wFTS := run code jt cutsFX fTS.i fTS.S

sym_walk wFTL := run code jt cutsFX fTL.i fTL.S

/-! ## `malloc(24 · len)` -/

theorem fDr_regs : wFTM0.S1.reg .rsp = some (.ptr 0 0) ∧ wFTM0.S1.reg .rdi = some (tabBytes 864) := by
  decide +kernel

/-- **`malloc` for DEREF's padding**, from `fDr` to `fTM`: the columns copied to the frame's 408. -/
theorem fDr_call : callOk2 (σTab 864) [(.rax, 48)] [] fDr fTM 10 wFTM0.S1 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem fDr_cov : (fDr.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP (σTab 864) (exOf [(.rax, 48)] []) fDr fTM 10) =
    true := by
  decide +kernel

theorem fDr_moves : movedW wFTM0.S1 848 408 3 = true ∧ movedW wFTM0.S1 200 200 6 = true ∧
    (tsF.all fun q => untouched wFTM0.S1 0 q.1 104) = true := by
  decide +kernel

/-! ## The null test, `memset`, the last element -/

theorem fTM_edge : edgeOk2 [] fTM fTB 10 wFTM.S1 [] = true := by decide +kernel

theorem fTM_within : writesWithin wFTM.S1 [] = true := by decide +kernel

theorem fTM_cov : (fTM.dirty ++ []).all (coveredP [] [] fTM fTB 10) = true := by decide +kernel

theorem fTB_regs : wFTB.S1.reg .rsp = some (.ptr 0 0) ∧ wFTB.S1.reg .rdi = some (.var 48) ∧
    wFTB.S1.reg .rsi = some (.lit 0) ∧ wFTB.S1.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 18446744073709551592)) := by
  decide +kernel

theorem fTB_call : callOk2 [] [] [] fTB fTS 10 wFTB.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fTB_cov : (fTB.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [] []) fTB fTS) = true := by
  decide +kernel

/-- DEREF's records after the columns' move: the four `Table`s, the columns at 408, the `Flushes` at 200. -/
def recsFX : List (Nat × Nat) := [(1176, 104), (1032, 104), (920, 104), (1832, 104), (408, 24), (200, 48)]

theorem fTB_writes : (recsFX.all fun q => untouched wFTB.S1 0 q.1 q.2) = true := by
  decide +kernel

theorem fTS_edge : edgeOk2 [(55, lastAt)] fTS fTL 10 wFTS.S0 [] = true := by decide +kernel

theorem fTS_within : writesWithin wFTS.S0 [] = true := by decide +kernel

theorem fTS_cov : (fTS.dirty ++ []).all (covered [(55, lastAt)] [] fTS fTL) = true := by decide +kernel

/-! ## The `Table` at the frame's 88 -/

theorem fTL_edge : edgeOk2 [] fTL gF 10 wFTL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem fTL_within : writesWithin wFTL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem fTL_cov : (fTL.dirty ++ [(0, 0, 2064), (10, 0, 24)]).all (coveredP [] [] fTL gF 10) = true := by
  decide +kernel

/-- The leaf's words: the columns and the `Flushes` copied, the padding's header, the opcode, the last element. -/
theorem fTL_words : copied wFTL.S0 0 88 0 408 3 = true ∧ copied wFTL.S0 0 136 0 200 6 = true ∧
    ([(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit 3)].all fun w => wrote wFTL.S0 0 (88 + w.1) w.2) =
      true ∧ ((List.range 3).all fun j => wrote wFTL.S0 10 (8 * j) (.lit 0)) = true ∧
    (tsF.all fun q => untouched wFTL.S0 0 q.1 104) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
