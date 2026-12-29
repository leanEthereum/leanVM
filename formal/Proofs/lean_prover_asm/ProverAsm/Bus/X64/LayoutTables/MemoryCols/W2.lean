module

public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::memory_cols`' walks: the second limb
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryCols ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr constW leafW keyW hasWord wroteLen)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wP1 := run code (jumpTable code) cuts (p 1).i (p 1).S

sym_walk wZ1 := run code (jumpTable code) cuts (z 1).i (z 1).S

sym_walk wA1 := run code (jumpTable code) cuts (a 1).i (a 1).S

sym_walk wI1 := run code (jumpTable code) cuts (i1 1).i (i1 1).S

sym_walk wJ1 := run code (jumpTable code) cuts (j1 1).i (j1 1).S

sym_walk wK1 := run code (jumpTable code) cuts (k1 1).i (k1 1).S

sym_walk wL1 := run code (jumpTable code) cuts (l1 1).i (l1 1).S

sym_walk wE1 := run code (jumpTable code) cuts (e1 1).i (e1 1).S

sym_walk wD1 := run code (jumpTable code) cuts (d1 1).i (d1 1).S

theorem p1_edge : edgeOk2 [] (p 1) (z 1) 8 wP1.S1 [] = true := by decide +kernel

theorem a1_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wA1.S0 0 q.1 q.2) = true := by decide +kernel

theorem j1_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wJ1.S0 0 q.1 q.2) = true := by decide +kernel

theorem l1_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wL1.S0 0 q.1 q.2) = true := by decide +kernel

theorem e1_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wE1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **With a column**, from `z 1` to `a 1`. -/
theorem z1_col : edgeOk2 [] (z 1) (aN 1) 9 wZ1.S1 [(0, 0, 224), (8, 0, 544)] = true := by decide +kernel

theorem z1_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wZ1.S1 0 q.1 q.2) = true := by decide +kernel

/-- **No second column**, from `z 1` to `u 1`: `constant(0)` at the frame's 128. -/
theorem z1_none : edgeOk2 [] (z 1) (u 1) 8 wZ1.S0 [(0, 0, 224), (8, 0, 544)] = true := by decide +kernel

theorem z1_const : (formWr 0 128 8 ++ constW 8 (0, 0, 0)).all (hasWord (z 1) wZ1.S0) = true := by decide +kernel

theorem z1_len : wroteLen wZ1.S0 8 = true := by decide +kernel

theorem z1_kept : (([104] : List Nat).all fun o => movedRe (z 1) wZ1.S0 o o) = true := by decide +kernel

/-- **The column read and `malloc(8)`**, from `a 1` to `i1 1`. -/
theorem a1_call :
    callOk2 [(40, .load 6 0 8)] [(.rax, 51)] [] (a 1) (i1 1) 9 wA1.S0 [(0, 0, 224)] [] [] = true := by
  decide +kernel

theorem a1_regs : wA1.S0.reg .rsp = some (.ptr 0 0) ∧ wA1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem i1_edge : edgeOk2 [] (i1 1) (j1 1) 9 wI1.S1 [] = true := by decide +kernel

/-- **The key and `malloc(544)`**, from `j1 1` to `k1 1`. -/
theorem j1_call :
    callOk2 [] [(.rax, 52)] [] (j1 1) (k1 1) 10 wJ1.S0 [(0, 0, 224), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem j1_regs : wJ1.S0.reg .rsp = some (.ptr 0 0) ∧ wJ1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k1_edge : edgeOk2 [] (k1 1) (l1 1) 10 wK1.S1 [] = true := by decide +kernel

/-- **The leaf written**, from `l1 1` to `e1 1`. -/
theorem l1_edge :
    edgeOk2 [(41, .ptr 8 0), (42, .ptr 10 0)] (l1 1) (e1 1) 8 wL1.S0 [(10, 0, 544)] = true := by
  decide +kernel

theorem l1_node : ((leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord (l1 1) wL1.S0) = true := by decide +kernel

theorem l1_len : wroteLen wL1.S0 10 = true := by decide +kernel

/-- **The free of the zero leaf**, from `e1 1` to `d1 1`. -/
theorem e1_call : callOk2 [] [] [] (e1 1) (d1 1) 8 wE1.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e1_regs : wE1.S0.reg .rsp = some (.ptr 0 0) ∧ wE1.S0.reg .rdi = some (.var 41) := by decide +kernel

sym_walk wU1 := run code (jumpTable code) cuts (u 1).i (u 1).S

/-- **The value a form** at the frame's 128, from `d1 1` to `u 1`. -/
theorem d1_edge : edgeOk2 [] (d1 1) (u 1) 8 wD1.S0 [(0, 0, 224)] = true := by decide +kernel

theorem d1_form :
    ([⟨0, 128, 8, .var 42⟩, ⟨0, 136, 8, .lit 0⟩, ⟨0, 144, 8, .lit 1⟩] : List Write).all (hasWord (d1 1) wD1.S0) =
      true := by
  decide +kernel

theorem d1_kept : (([104] : List Nat).all fun o => movedRe (d1 1) wD1.S0 o o) = true := by decide +kernel

/-- **`malloc(544)`**, from `u 1` to `p 2`. -/
theorem u1_call : callOk2 [] [(.rax, 50)] [] (u 1) (p 2) 8 wU1.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem u1_regs : wU1.S0.reg .rsp = some (.ptr 0 0) ∧ wU1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem u1_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wU1.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
