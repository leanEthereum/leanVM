module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Bytecode.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::bytecode`'s walks: `pair`, the drops and the return
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesBytecode ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (hasWord)

set_option Elab.async false

@[expose] public section

sym_walk wG1 := run code (jumpTable code) cuts g1.i g1.S

sym_walk wG2 := run code (jumpTable code) cuts g2.i g2.S

sym_walk wG3 := run code (jumpTable code) cuts g3.i g3.S

sym_walk wG4 := run code (jumpTable code) cuts g4.i g4.S

sym_walk wG5 := run code (jumpTable code) cuts g5.i g5.S

theorem g1_regs : wG1.S0.reg .rsp = some (.ptr 0 0) ∧ wG1.S0.reg .rdi = some (.var 5) ∧
    wG1.S0.reg .rsi = some (.ptr 0 184) ∧ wG1.S0.reg .rdx = some (.ptr 0 232) := by decide +kernel

/-- **`pair`**, from `g1` to `g2`. -/
theorem g1_call : callOk2 [] [] [] g1 g2 2 wG1.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem g1_writes :
    ([(40, 24), (64, 24), (136, 24), (184, 24), (232, 24)].all fun q => untouched wG1.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem g2_regs : wG2.S0.reg .rsp = some (.ptr 0 0) ∧ wG2.S0.reg .rdi = some (.ptr 0 40) ∧
    wG2.S0.reg .rsi = some (.lit 2) := by decide +kernel

/-- **The drop of `prefix`**, from `g2` to `g3`. -/
theorem g2_call : callOk2 [] [] [] g2 g3 2 wG2.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem g2_writes : (untouched wG2.S0 0 40 48 && untouched wG2.S0 0 136 24) = true := by decide +kernel

theorem g3_regs : wG3.S0.reg .rsp = some (.ptr 0 0) ∧ wG3.S0.reg .rdi = some (.var 40) ∧
    wG3.S0.reg .rsi = some (.var 41) := by decide +kernel

/-- **The drop of the suffix**, from `g3` to `g4`. -/
theorem g3_call : callOk2 [] [] [] g3 g4 2 wG3.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem g3_writes : untouched wG3.S0 0 136 24 = true := by decide +kernel

theorem g3_words : sufW.all (hasWord g3 wG3.S0) = true := by decide +kernel

theorem g4_regs : wG4.S1.reg .rsp = some (.ptr 0 0) ∧ wG4.S1.reg .rdi = some (.var 40) := by decide +kernel

/-- **The free of the suffix's buffer**, from `g4` to `g5`. -/
theorem g4_call : callOk2 [] [] [] g4 g5 2 wG4.S1 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem g4_words : sufW.all (hasWord g4 wG4.S1) = true := by decide +kernel

/-- **The return**. -/
theorem g5_exit : exitOk 304 g5.toCut wG5.S0 (.var 16) [(0, 0, 304)] = true := by decide +kernel

theorem g5_within : writesWithin wG5.S0 [(0, 0, 304)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
