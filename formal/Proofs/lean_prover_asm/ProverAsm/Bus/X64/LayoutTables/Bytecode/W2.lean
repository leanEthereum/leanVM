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
# `Flushes::bytecode`'s walks: the two vectors, their `concat` and their drops
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesBytecode ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr hasWord wroteLen coveredP)

set_option Elab.async false

@[expose] public section

sym_walk wE0 := run code (jumpTable code) cuts e0.i e0.S

sym_walk wE1 := run code (jumpTable code) cuts e1.i e1.S

sym_walk wE2 := run code (jumpTable code) cuts e2.i e2.S

sym_walk wE3 := run code (jumpTable code) cuts e3.i e3.S

sym_walk wC1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk wC2 := run code (jumpTable code) cuts c2.i c2.S

sym_walk wC3 := run code (jumpTable code) cuts c3.i c3.S

sym_walk wC4 := run code (jumpTable code) cuts c4.i c4.S

theorem e0_regs : wE0.S0.reg .rsp = some (.ptr 0 0) ∧ wE0.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `e0` to `e1`. -/
theorem e0_call : callOk2 [] [(.rax, 51)] [] e0 e1 9 wE0.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

/-- **A block**, from `e1` to `e2`: region 9. -/
theorem e1_edge : edgeOk2 [] e1 e2 9 wE1.S1 [] = true := by decide +kernel

theorem e1_within : writesWithin wE1.S1 [] = true := by decide +kernel

/-- The ghosts that the leaf from `e2` names: `operands`' words, the first vector's buffer. -/
def σE2 : List (Nat × Sym) := [(31, .load 1 0 8), (32, .load 1 8 8), (33, .load 1 16 8), (43, .ptr 8 0)]

/-- The leaf of `constant(v)`, `v` the accumulator (ghosts 24 to 26), in region `r`. -/
def constG (r : Nat) : List Write :=
  [⟨r, 0, 8, .lit 0⟩, ⟨r, 8, 8, .lit 0⟩, ⟨r, 16, 8, .lit 8⟩, ⟨r, 24, 8, .lit 0⟩, ⟨r, 272, 8, .var 24⟩,
    ⟨r, 280, 8, .var 25⟩, ⟨r, 288, 8, .var 26⟩]

/-- **The two vectors**, from `e2` to `e3`: the constant's leaf, its form in the buffer, the headers. -/
theorem e2_edge : edgeOk2 σE2 e2 e3 8 wE2.S0 [(0, 0, 304), (8, 0, 24), (9, 0, 544)] = true := by decide +kernel

theorem e2_const : (formWr 8 0 9 ++ constG 9).all (hasWord e2 wE2.S0) = true := by decide +kernel

theorem e2_len : wroteLen wE2.S0 9 = true := by decide +kernel

theorem e2_vec :
    ([⟨0, 40, 8, .lit 1⟩, ⟨0, 48, 8, .ptr 8 0⟩, ⟨0, 56, 8, .lit 1⟩] : List Write).all (hasWord e2 wE2.S0) = true := by
  decide +kernel

/-- `concat`'s arguments: RDI the frame's 136, RSI the two vectors at 40. -/
theorem e3_regs : wE3.S0.reg .rsp = some (.ptr 0 0) ∧ wE3.S0.reg .rdi = some (.ptr 0 136) ∧
    wE3.S0.reg .rsi = some (.ptr 0 40) := by decide +kernel

/-- **`concat`**, from `e3` to `c1`. -/
theorem e3_call :
    callOk2 [] [] [(0, 136, 42), (0, 144, 40), (0, 152, 41)] e3 c1 7 wE3.S0 [(0, 0, 304)]
      [(0, 136, 160)] [] = true := by
  decide +kernel

theorem e3_words : (vecW ++ opsW).all (hasWord e3 wE3.S0) = true := by decide +kernel

theorem e3_writes : untouched wE3.S0 0 40 24 = true := by decide +kernel

theorem c1_regs : wC1.S0.reg .rsp = some (.ptr 0 0) ∧ wC1.S0.reg .rdi = some (.var 43) ∧
    wC1.S0.reg .rsi = some (.lit 1) := by decide +kernel

/-- **The drop of `[constant(gpow(opcode))]`**, from `c1` to `c2`. -/
theorem c1_call : callOk2 [] [] [] c1 c2 7 wC1.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem c1_writes : ([(136, 24)].all fun q => untouched wC1.S0 0 q.1 q.2) = true := by decide +kernel

theorem c2_regs : wC2.S0.reg .rsp = some (.ptr 0 0) ∧ wC2.S0.reg .rdi = some (.var 43) := by decide +kernel

/-- **The free of its buffer**, from `c2` to `c3`. -/
theorem c2_call : callOk2 [] [] [] c2 c3 7 wC2.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem c2_writes : ([(136, 24)].all fun q => untouched wC2.S0 0 q.1 q.2) = true := by decide +kernel

theorem c3_regs : wC3.S0.reg .rsp = some (.ptr 0 0) ∧ wC3.S0.reg .rdi = some (.var 32) ∧
    wC3.S0.reg .rsi = some (.var 33) := by decide +kernel

/-- **The drop of `operands`**, from `c3` to `c4`. -/
theorem c3_call : callOk2 [] [] [] c3 c4 7 wC3.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem c3_writes : ([(136, 24)].all fun q => untouched wC3.S0 0 q.1 q.2) = true := by decide +kernel

theorem c4_regs : wC4.S1.reg .rsp = some (.ptr 0 0) ∧ wC4.S1.reg .rdi = some (.var 32) := by decide +kernel

/-- **The free of `operands`' buffer**, from `c4` to `d0`. -/
theorem c4_call : callOk2 [] [] [] c4 d0 7 wC4.S1 [(0, 0, 304)] [] [] = true := by decide +kernel

theorem c4_writes : ([(136, 24)].all fun q => untouched wC4.S1 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
