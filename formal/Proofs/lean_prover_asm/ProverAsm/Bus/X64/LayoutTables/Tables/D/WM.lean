module

public import ProverAsm.Bus.X64.LayoutTables.Tables.D.WX
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.D.WX
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts

/-!
# `tables`' phase D: the walks of MUL's `Table` (`arX` to E's entry `eD`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wArX := run code jt cutsD arX.i arX.S

sym_walk wArN2 := run code jt cutsD arN2.i arN2.S

sym_walk wArF2 := run code jt cutsD arF2.i arF2.S

sym_walk wArTM2 := run code jt cutsD arTM2.i arTM2.S

sym_walk wArTB2 := run code jt cutsD arTB2.i arTB2.S

sym_walk wArTS2 := run code jt cutsD arTS2.i arTS2.S

sym_walk wArTL2 := run code jt cutsD arTL2.i arTL2.S

/-- The two `Table`s before MUL's: KECCAK's and XOR's. -/
def recsArX : List (Nat × Nat) := [(1832, 104), (1176, 104)]

/-! ## `named(ARITH_COLUMNS)` and `flushes_arith(MUL, true)` -/

theorem arX_regs : wArX.S0.reg .rsp = some (.ptr 0 0) ∧ wArX.S0.reg .rdi = some (.ptr 0 920) ∧
    wArX.S0.reg .rsi = some (.label arithColumnsLabel) ∧ wArX.S0.reg .rdx = some (.lit 15) := by
  decide +kernel

/-- **`named`**, from `arX` to `arN2`. -/
theorem arX_call : callOk2 [] [] [] arX arN2 10 wArX.S0 [(0, 0, 2064)] [(0, 920, 944)] [] = true := by decide +kernel

theorem arX_writes : (recsArX.all fun q => untouched wArX.S0 0 q.1 q.2) = true := by decide +kernel

/-- `flushes_arith`'s arguments: RDI the `Flushes` (the frame's 88), RSI the opcode `1`, RDX `true`. -/
theorem arN2_regs : wArN2.S0.reg .rsp = some (.ptr 0 0) ∧ wArN2.S0.reg .rdi = some (.ptr 0 88) ∧
    wArN2.S0.reg .rsi = some (.lit 1) ∧ wArN2.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`flushes_arith`**, from `arN2` to `arF2`. -/
theorem arN2_call : callOk2 [] [] [] arN2 arF2 10 wArN2.S0 [(0, 0, 2064)] [(0, 88, 136)] [] = true := by
  decide +kernel

theorem arN2_writes : ((recsArX ++ [(920, 24)]).all fun q => untouched wArN2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `malloc(24 · len)` -/

theorem arF2_regs : wArF2.S1.reg .rsp = some (.ptr 0 0) ∧ wArF2.S1.reg .rdi = some (tabBytes 936) := by
  decide +kernel

/-- **`malloc` for MUL's padding**, from `arF2` to `arTM2`. -/
theorem arF2_call : callOk2 (σTab 936) [(.rax, 48)] [] arF2 arTM2 10 wArF2.S1 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem arF2_cov :
    (arF2.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP (σTab 936) (exOf [(.rax, 48)] []) arF2 arTM2 10) = true := by
  decide +kernel

theorem arF2_moves : movedW wArF2.S1 920 920 3 = true ∧ movedW wArF2.S1 88 88 6 = true ∧
    (recsArX.all fun q => untouched wArF2.S1 0 q.1 104) = true := by
  decide +kernel

/-! ## The null test, `memset`, the last element -/

theorem arTM2_edge : edgeOk2 [] arTM2 arTB2 10 wArTM2.S1 [] = true := by decide +kernel

theorem arTM2_within : writesWithin wArTM2.S1 [] = true := by decide +kernel

theorem arTM2_cov : (arTM2.dirty ++ []).all (coveredP [] [] arTM2 arTB2 10) = true := by decide +kernel

theorem arTB2_regs : wArTB2.S1.reg .rsp = some (.ptr 0 0) ∧ wArTB2.S1.reg .rdi = some (.var 48) ∧
    wArTB2.S1.reg .rsi = some (.lit 0) ∧
    wArTB2.S1.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 18446744073709551592)) := by
  decide +kernel

theorem arTB2_call : callOk2 [] [] [] arTB2 arTS2 10 wArTB2.S1 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem arTB2_cov : (arTB2.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [] []) arTB2 arTS2) = true := by
  decide +kernel

/-- MUL's records at the padding: KECCAK's and XOR's `Table`s, the columns at 920, the `Flushes` at 88. -/
def recsArT2 : List (Nat × Nat) := [(1832, 104), (1176, 104), (920, 24), (88, 48)]

theorem arTB2_writes : (recsArT2.all fun q => untouched wArTB2.S1 0 q.1 q.2) = true := by decide +kernel

theorem arTS2_edge : edgeOk2 [(55, lastAt)] arTS2 arTL2 10 wArTS2.S0 [] = true := by decide +kernel

theorem arTS2_within : writesWithin wArTS2.S0 [] = true := by decide +kernel

theorem arTS2_cov : (arTS2.dirty ++ []).all (covered [(55, lastAt)] [] arTS2 arTL2) = true := by decide +kernel

/-! ## MUL's `Table` at the frame's 1032 -/

theorem arTL2_edge : edgeOk2 [] arTL2 eD 10 wArTL2.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem arTL2_within : writesWithin wArTL2.S0 [(0, 0, 2064), (10, 0, 24)] = true := by decide +kernel

theorem arTL2_cov : (arTL2.dirty ++ [(0, 0, 2064), (10, 0, 24)]).all (coveredP [] [] arTL2 eD 10) = true := by
  decide +kernel

/-- The leaf's words: the columns and the `Flushes` copied, the padding's header, the opcode `1`, the last
element. -/
theorem arTL2_words : copied wArTL2.S0 0 1032 0 920 3 = true ∧ copied wArTL2.S0 0 1080 0 88 6 = true ∧
    ([(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit 1)].all fun w => wrote wArTL2.S0 0 (1032 + w.1) w.2) =
      true ∧ ((List.range 3).all fun j => wrote wArTL2.S0 10 (8 * j) (.lit 0)) = true ∧
    (recsArX.all fun q => untouched wArTL2.S0 0 q.1 104) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
