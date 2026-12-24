module

public import ProverAsm.Bus.X64.LayoutTables.Tables.D.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.D.W1

/-!
# `tables`' phase D: the walks of XOR's `Table` (`arF` to `arX`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wArF := run code jt cutsD arF.i arF.S

sym_walk wArTM := run code jt cutsD arTM.i arTM.S

sym_walk wArTB := run code jt cutsD arTB.i arTB.S

sym_walk wArTS := run code jt cutsD arTS.i arTS.S

sym_walk wArTL := run code jt cutsD arTL.i arTL.S

/-! ## `malloc(24 · len)` -/

theorem arF_regs : wArF.S1.reg .rsp = some (.ptr 0 0) ∧ wArF.S1.reg .rdi = some (tabBytes 936) := by decide +kernel

/-- **`malloc` for XOR's padding**, from `arF` to `arTM`. -/
theorem arF_call : callOk2 (σTab 936) [(.rax, 48)] [] arF arTM 10 wArF.S1 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem arF_cov : (arF.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP (σTab 936) (exOf [(.rax, 48)] []) arF arTM 10) =
    true := by
  decide +kernel

/-- The columns and the `Flushes` stay where `named` and `flushes_arith` wrote them; KECCAK's `Table` untouched. -/
theorem arF_moves : movedW wArF.S1 920 920 3 = true ∧ movedW wArF.S1 88 88 6 = true ∧
    (recsAr.all fun q => untouched wArF.S1 0 q.1 104) = true := by
  decide +kernel

/-! ## The null test, `memset`, the last element -/

theorem arTM_edge : edgeOk2 [] arTM arTB 10 wArTM.S1 [] = true := by decide +kernel

theorem arTM_within : writesWithin wArTM.S1 [] = true := by decide +kernel

theorem arTM_cov : (arTM.dirty ++ []).all (coveredP [] [] arTM arTB 10) = true := by decide +kernel

theorem arTB_regs : wArTB.S1.reg .rsp = some (.ptr 0 0) ∧ wArTB.S1.reg .rdi = some (.var 48) ∧
    wArTB.S1.reg .rsi = some (.lit 0) ∧
    wArTB.S1.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 18446744073709551592)) := by
  decide +kernel

theorem arTB_call : callOk2 [] [] [] arTB arTS 10 wArTB.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem arTB_cov : (arTB.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [] []) arTB arTS) = true := by
  decide +kernel

/-- XOR's records at the padding: KECCAK's `Table`, the columns at 920, the `Flushes` at 88. -/
def recsArT : List (Nat × Nat) := [(1832, 104), (920, 24), (88, 48)]

theorem arTB_writes : (recsArT.all fun q => untouched wArTB.S1 0 q.1 q.2) = true := by decide +kernel

theorem arTS_edge : edgeOk2 [(55, lastAt)] arTS arTL 10 wArTS.S0 [] = true := by decide +kernel

theorem arTS_within : writesWithin wArTS.S0 [] = true := by decide +kernel

theorem arTS_cov : (arTS.dirty ++ []).all (covered [(55, lastAt)] [] arTS arTL) = true := by decide +kernel

/-! ## XOR's `Table` at the frame's 1176 -/

theorem arTL_edge : edgeOk2 [] arTL arX 10 wArTL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem arTL_within : writesWithin wArTL.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem arTL_cov : (arTL.dirty ++ [(0, 0, 2064), (10, 0, 24)]).all (coveredP [] [] arTL arX 10) = true := by
  decide +kernel

/-- The leaf's words: the columns and the `Flushes` copied, the padding's header, the opcode `0`, the last
element. -/
theorem arTL_words : copied wArTL.S0 0 1176 0 920 3 = true ∧ copied wArTL.S0 0 1224 0 88 6 = true ∧
    ([(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit 0)].all fun w => wrote wArTL.S0 0 (1176 + w.1) w.2) =
      true ∧ ((List.range 3).all fun j => wrote wArTL.S0 10 (8 * j) (.lit 0)) = true ∧
    (recsAr.all fun q => untouched wArTL.S0 0 q.1 104) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
