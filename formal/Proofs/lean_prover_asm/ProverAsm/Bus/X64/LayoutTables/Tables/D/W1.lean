module

public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.D.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1

/-!
# `tables`' phase D: the walks from `arC` to `arF`

`malloc(624)` for the result's buffer, its null test, the buffer as region 6, then `named(ARITH_COLUMNS)` and
`flushes_arith(XOR, false)`: each walk's leaf and its checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wArC := run code jt cutsD arC.i arC.S

sym_walk wArM := run code jt cutsD arM.i arM.S

sym_walk wArM1 := run code jt cutsD arM1.i arM1.S

sym_walk wArB := run code jt cutsD arB.i arB.S

sym_walk wArR := run code jt cutsD arR.i arR.S

sym_walk wArN := run code jt cutsD arN.i arN.S

/-- KECCAK's `Table`, the one record before D's (offset, bytes). -/
def recsAr : List (Nat × Nat) := [(1832, 104)]

/-! ## The result's buffer -/

theorem arC_regs : wArC.S0.reg .rsp = some (.ptr 0 0) ∧ wArC.S0.reg .rdi = some (.lit 624) := by decide +kernel

/-- **`malloc(624)`**, from `arC` to `arM`. -/
theorem arC_call : callOk2 [] [(.rax, 48)] [] arC arM 10 wArC.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem arC_writes : (recsAr.all fun q => untouched wArC.S0 0 q.1 q.2) = true := by decide +kernel

/-- The block stored at the frame's 392. -/
theorem arM_edge : edgeOk2 [] arM arM1 10 wArM.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem arM_within : writesWithin wArM.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem arM_cov : (arM.dirty ++ [(0, 0, 2064)]).all (coveredP [] [] arM arM1 10) = true := by decide +kernel

theorem arM_writes : (recsAr.all fun q => untouched wArM.S0 0 q.1 q.2) = true := by decide +kernel

/-- The null test: the block region 10. -/
theorem arM1_edge : edgeOk2 [] arM1 arB 10 wArM1.S1 [] = true := by decide +kernel

theorem arM1_within : writesWithin wArM1.S1 [] = true := by decide +kernel

/-- The block becomes region 6, the result's buffer (ghost 22). -/
theorem arB_edge : edgeOk2 [(22, .var 48)] arB arR 10 wArB.S0 [] = true := by decide +kernel

theorem arB_within : writesWithin wArB.S0 [] = true := by decide +kernel

theorem arB_cov : (arB.dirty ++ []).all (covered [(22, .var 48)] [] arB arR) = true := by decide +kernel

/-! ## `named(ARITH_COLUMNS)` and `flushes_arith(XOR, false)` -/

/-- `named`'s arguments: RDI the columns' header (the frame's 920), RSI and RDX `ARITH_COLUMNS`. -/
theorem arR_regs : wArR.S0.reg .rsp = some (.ptr 0 0) ∧ wArR.S0.reg .rdi = some (.ptr 0 920) ∧
    wArR.S0.reg .rsi = some (.label arithColumnsLabel) ∧ wArR.S0.reg .rdx = some (.lit 15) := by
  decide +kernel

/-- **`named`**, from `arR` to `arN`. -/
theorem arR_call : callOk2 [] [] [] arR arN 10 wArR.S0 [(0, 0, 2064)] [(0, 920, 944)] [] = true := by decide +kernel

theorem arR_writes : (recsAr.all fun q => untouched wArR.S0 0 q.1 q.2) = true := by decide +kernel

/-- `flushes_arith`'s arguments: RDI the `Flushes` (the frame's 88), RSI the opcode `0`, RDX `false`. -/
theorem arN_regs : wArN.S0.reg .rsp = some (.ptr 0 0) ∧ wArN.S0.reg .rdi = some (.ptr 0 88) ∧
    wArN.S0.reg .rsi = some (.lit 0) ∧ wArN.S0.reg .rdx = some (.lit 0) := by
  decide +kernel

/-- **`flushes_arith`**, from `arN` to `arF`. -/
theorem arN_call : callOk2 [] [] [] arN arF 10 wArN.S0 [(0, 0, 2064)] [(0, 88, 136)] [] = true := by decide +kernel

theorem arN_writes : ((recsAr ++ [(920, 24)]).all fun q => untouched wArN.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
