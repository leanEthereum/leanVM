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
# `Flushes::bytecode`'s walks: `prefix` and the rows
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesBytecode ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr formW constW leafW keyW hasWord wroteLen)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wD0 := run code (jumpTable code) cuts d0.i d0.S

sym_walk wD1 := run code (jumpTable code) cuts d1.i d1.S

sym_walk wD2 := run code (jumpTable code) cuts d2.i d2.S

sym_walk wD3 := run code (jumpTable code) cuts d3.i d3.S

sym_walk wD4 := run code (jumpTable code) cuts d4.i d4.S

sym_walk wD5 := run code (jumpTable code) cuts d5.i d5.S

sym_walk wD6 := run code (jumpTable code) cuts d6.i d6.S

sym_walk wD7 := run code (jumpTable code) cuts d7.i d7.S

sym_walk wD8 := run code (jumpTable code) cuts d8.i d8.S

sym_walk wF1 := run code (jumpTable code) cuts f1.i f1.S

sym_walk wF2 := run code (jumpTable code) cuts f2.i f2.S

sym_walk wF3 := run code (jumpTable code) cuts f3.i f3.S

sym_walk wF4 := run code (jumpTable code) cuts f4.i f4.S

sym_walk wF5 := run code (jumpTable code) cuts f5.i f5.S

sym_walk wF6 := run code (jumpTable code) cuts f6.i f6.S

sym_walk wF7 := run code (jumpTable code) cuts f7.i f7.S

theorem d0_regs : wD0.S0.reg .rsp = some (.ptr 0 0) ∧ wD0.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `d0` to `d1`. -/
theorem d0_call : callOk2 [] [(.rax, 52)] [] d0 d1 7 wD0.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem d0_writes : ([(136, 24)].all fun q => untouched wD0.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `d1` to `d2`: region 7. -/
theorem d1_edge : edgeOk2 [] d1 d2 7 wD1.S1 [] = true := by decide +kernel

theorem d1_within : writesWithin wD1.S1 [] = true := by decide +kernel

/-- **`constant(SEP_BYTECODE)`**, from `d2` to `d3`: at the frame's 8. -/
theorem d2_edge : edgeOk2 [] d2 d3 7 wD2.S0 [(0, 0, 304), (7, 0, 544)] = true := by decide +kernel

theorem d2_const : (formWr 0 8 7 ++ constW 7 (4, 0, 0)).all (hasWord d2 wD2.S0) = true := by decide +kernel

theorem d2_len : wroteLen wD2.S0 7 = true := by decide +kernel

theorem d2_writes : ([(136, 24)].all fun q => untouched wD2.S0 0 q.1 q.2) = true := by decide +kernel

theorem d3_regs : wD3.S0.reg .rsp = some (.ptr 0 0) ∧ wD3.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `d3` to `d4`. -/
theorem d3_call : callOk2 [] [(.rax, 53)] [] d3 d4 7 wD3.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem d3_writes : ([(8, 24), (136, 24)].all fun q => untouched wD3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `d4` to `d5`: region 7. -/
theorem d4_edge : edgeOk2 [] d4 d5 7 wD4.S1 [] = true := by decide +kernel

theorem d4_within : writesWithin wD4.S1 [] = true := by decide +kernel

theorem d5_regs : wD5.S0.reg .rsp = some (.ptr 0 0) ∧ wD5.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `d5` to `d6`. -/
theorem d5_call : callOk2 [] [(.rax, 54)] [] d5 d6 8 wD5.S0 [(0, 0, 304), (7, 0, 8)] [] [] = true := by decide +kernel

theorem d5_writes : ([(8, 24), (136, 24)].all fun q => untouched wD5.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `d6` to `d7`: region 8. -/
theorem d6_edge : edgeOk2 [] d6 d7 8 wD6.S1 [] = true := by decide +kernel

theorem d6_within : writesWithin wD6.S1 [] = true := by decide +kernel

/-- **`prefix`**, from `d7` to `d8`: `col(pc, 0)` built inline at the frame's 64, the constant moved to 40. -/
theorem d7_edge : edgeOk2 [] d7 d8 7 wD7.S0 [(0, 0, 304), (8, 0, 544)] = true := by decide +kernel

theorem d7_inline : (formW 64 8 ++ (leafW 8 7 1).take 7 ++ keyW 7 [.var 4]).all (hasWord d7 wD7.S0) = true := by
  decide +kernel

theorem d7_len : wroteLen wD7.S0 8 = true := by decide +kernel

theorem d7_moved : movedRe d7 wD7.S0 8 40 = true := by decide +kernel

theorem d7_writes : ([(136, 24)].all fun q => untouched wD7.S0 0 q.1 q.2) = true := by decide +kernel

theorem d8_regs : wD8.S0.reg .rsp = some (.ptr 0 0) ∧ wD8.S0.reg .rdi = some (.ptr 0 208) ∧
    wD8.S0.reg .rsi = some (.var 3) ∧ wD8.S0.reg .rdx = some (.lit 1) := by decide +kernel

/-- **`col(count, 1)`**, from `d8` to `f1`. -/
theorem d8_call : callOk2 [] [] [] d8 f1 7 wD8.S0 [(0, 0, 304)] [(0, 208, 232)] [] = true := by decide +kernel

theorem d8_writes : ([(40, 24), (64, 24), (136, 24)].all fun q => untouched wD8.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem f1_regs : wF1.S0.reg .rsp = some (.ptr 0 0) ∧ wF1.S0.reg .rdi = some (.ptr 0 184) ∧
    wF1.S0.reg .rsi = some (.ptr 0 160) ∧ wF1.S0.reg .rdx = some (.ptr 0 208) := by decide +kernel

/-- **The first `counted`**, from `f1` to `f2`. -/
theorem f1_call : callOk2 [] [] [] f1 f2 7 wF1.S0 [(0, 0, 304)] [(0, 184, 208)] [] = true := by decide +kernel

theorem f1_words : (envW ++ sufW).all (hasWord f1 wF1.S0) = true := by decide +kernel

theorem f1_writes : ([(40, 24), (64, 24), (208, 24), (136, 24)].all fun q => untouched wF1.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem f2_regs : wF2.S0.reg .rsp = some (.ptr 0 0) ∧ wF2.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `f2` to `f3`. -/
theorem f2_call : callOk2 [] [(.rax, 55)] [] f2 f3 7 wF2.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem f2_writes : ([(40, 24), (64, 24), (136, 24), (184, 24)].all fun q => untouched wF2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **A block**, from `f3` to `f4`: region 7. -/
theorem f3_edge : edgeOk2 [] f3 f4 7 wF3.S1 [] = true := by decide +kernel

theorem f3_within : writesWithin wF3.S1 [] = true := by decide +kernel

theorem f4_regs : wF4.S0.reg .rsp = some (.ptr 0 0) ∧ wF4.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `f4` to `f5`. -/
theorem f4_call : callOk2 [] [(.rax, 56)] [] f4 f5 8 wF4.S0 [(0, 0, 304), (7, 0, 8)] [] [] = true := by decide +kernel

theorem f4_writes : ([(40, 24), (64, 24), (136, 24), (184, 24)].all fun q => untouched wF4.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **A block**, from `f5` to `f6`: region 8. -/
theorem f5_edge : edgeOk2 [] f5 f6 8 wF5.S1 [] = true := by decide +kernel

theorem f5_within : writesWithin wF5.S1 [] = true := by decide +kernel

/-- **`col(count, 0)`**, from `f6` to `f7`: at the frame's 8. -/
theorem f6_edge : edgeOk2 [] f6 f7 7 wF6.S0 [(0, 0, 304), (8, 0, 544)] = true := by decide +kernel

theorem f6_within : writesWithin wF6.S0 [(0, 0, 304), (8, 0, 544)] = true := by decide +kernel

theorem f6_inline : (formW 8 8 ++ (leafW 8 7 1).take 7 ++ keyW 7 [.var 3]).all (hasWord f6 wF6.S0) = true := by
  decide +kernel

theorem f6_len : wroteLen wF6.S0 8 = true := by decide +kernel

theorem f6_writes : ([(40, 24), (64, 24), (136, 24), (184, 24)].all fun q => untouched wF6.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem f7_regs : wF7.S0.reg .rsp = some (.ptr 0 0) ∧ wF7.S0.reg .rdi = some (.ptr 0 232) ∧
    wF7.S0.reg .rsi = some (.ptr 0 160) ∧ wF7.S0.reg .rdx = some (.ptr 0 8) := by decide +kernel

/-- **The second `counted`**, from `f7` to `g1`. -/
theorem f7_call : callOk2 [] [] [] f7 g1 2 wF7.S0 [(0, 0, 304)] [(0, 232, 256)] [] = true := by decide +kernel

theorem f7_words : (envW ++ sufW).all (hasWord f7 wF7.S0) = true := by decide +kernel

theorem f7_writes :
    ([(40, 24), (64, 24), (8, 24), (136, 24), (184, 24)].all fun q => untouched wF7.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
