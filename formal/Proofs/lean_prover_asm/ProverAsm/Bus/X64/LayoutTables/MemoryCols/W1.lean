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
# `Flushes::memory_cols`' walks: the first limb
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryCols ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (leafW keyW hasWord wroteLen)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts (entry).i (entry).S

sym_walk wS0 := run code (jumpTable code) cuts (s0).i (s0).S

/-- The ghosts at `s0`: the second and third column's addresses (the first's when the slice is shorter), the slice's. -/
def σS0 : List (Nat × Sym) :=
  [(22, .ite (.cmp .ult .W64 (.var 8) (.lit 2)) (.var 2) (.bin .add .W64 (.lit 8) (.var 2))),
    (23, .ite (.cmp .eq .W64 (.var 8) (.lit 3)) (.bin .add .W64 (.lit 16) (.var 2)) (.var 2)), (24, .ptr 1 0)]

/-- **The arguments saved**, from the entry to `s0`. -/
theorem entry_edge : edgeOk2 σS0 entry s0 6 wEntry.S0 [(0, 0, 224)] = true := by decide +kernel

theorem entry_within : writesWithin wEntry.S0 [(0, 0, 224)] = true := by decide +kernel

/-- **`malloc(544)`**, from `s0` to `p 0`. -/
theorem s0_call : callOk2 [] [(.rax, 50)] [] s0 (p 0) 8 wS0.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem s0_regs : wS0.S0.reg .rsp = some (.ptr 0 0) ∧ wS0.S0.reg .rdi = some (.lit 544) := by decide +kernel

sym_walk wP0 := run code (jumpTable code) cuts (p 0).i (p 0).S

sym_walk wZ0 := run code (jumpTable code) cuts (z 0).i (z 0).S

sym_walk wA0 := run code (jumpTable code) cuts (a 0).i (a 0).S

sym_walk wI0 := run code (jumpTable code) cuts (i1 0).i (i1 0).S

sym_walk wJ0 := run code (jumpTable code) cuts (j1 0).i (j1 0).S

sym_walk wK0 := run code (jumpTable code) cuts (k1 0).i (k1 0).S

sym_walk wL0 := run code (jumpTable code) cuts (l1 0).i (l1 0).S

sym_walk wE0 := run code (jumpTable code) cuts (e1 0).i (e1 0).S

sym_walk wD0 := run code (jumpTable code) cuts (d1 0).i (d1 0).S

theorem p0_edge : edgeOk2 [] (p 0) (z 0) 8 wP0.S1 [] = true := by decide +kernel

theorem a0_un : (([] : List (Nat × Nat)).all fun q => untouched wA0.S0 0 q.1 q.2) = true := by decide +kernel

theorem j0_un : (([] : List (Nat × Nat)).all fun q => untouched wJ0.S0 0 q.1 q.2) = true := by decide +kernel

theorem l0_un : (([] : List (Nat × Nat)).all fun q => untouched wL0.S0 0 q.1 q.2) = true := by decide +kernel

theorem e0_un : (([] : List (Nat × Nat)).all fun q => untouched wE0.S0 0 q.1 q.2) = true := by decide +kernel

/-- **With a column**, from `z 0` to `a 0`. -/
theorem z0_col : edgeOk2 [] (z 0) (aN 0) 9 wZ0.S0 [(0, 0, 224), (8, 0, 544)] = true := by decide +kernel

theorem z0_un : (([] : List (Nat × Nat)).all fun q => untouched wZ0.S0 0 q.1 q.2) = true := by decide +kernel

/-- **The column read and `malloc(8)`**, from `a 0` to `i1 0`. -/
theorem a0_call :
    callOk2 [(40, .load 1 0 8)] [(.rax, 51)] [] (a 0) (i1 0) 9 wA0.S0 [(0, 0, 224)] [] [] = true := by
  decide +kernel

theorem a0_regs : wA0.S0.reg .rsp = some (.ptr 0 0) ∧ wA0.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem i0_edge : edgeOk2 [] (i1 0) (j1 0) 9 wI0.S1 [] = true := by decide +kernel

/-- **The key and `malloc(544)`**, from `j1 0` to `k1 0`. -/
theorem j0_call :
    callOk2 [] [(.rax, 52)] [] (j1 0) (k1 0) 10 wJ0.S0 [(0, 0, 224), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem j0_regs : wJ0.S0.reg .rsp = some (.ptr 0 0) ∧ wJ0.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k0_edge : edgeOk2 [] (k1 0) (l1 0) 10 wK0.S1 [] = true := by decide +kernel

/-- **The leaf written**, from `l1 0` to `e1 0`. -/
theorem l0_edge :
    edgeOk2 [(41, .ptr 8 0), (42, .ptr 10 0)] (l1 0) (e1 0) 8 wL0.S0 [(10, 0, 544)] = true := by
  decide +kernel

theorem l0_node : ((leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord (l1 0) wL0.S0) = true := by decide +kernel

theorem l0_len : wroteLen wL0.S0 10 = true := by decide +kernel

/-- **The free of the zero leaf**, from `e1 0` to `d1 0`. -/
theorem e0_call : callOk2 [] [] [] (e1 0) (d1 0) 8 wE0.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e0_regs : wE0.S0.reg .rsp = some (.ptr 0 0) ∧ wE0.S0.reg .rdi = some (.var 41) := by decide +kernel

sym_walk wU0 := run code (jumpTable code) cuts (u 0).i (u 0).S

/-- **The value a form** at the frame's 104, from `d1 0` to `u 0`. -/
theorem d0_edge : edgeOk2 [] (d1 0) (u 0) 8 wD0.S0 [(0, 0, 224)] = true := by decide +kernel

theorem d0_form :
    ([⟨0, 104, 8, .var 42⟩, ⟨0, 112, 8, .lit 0⟩, ⟨0, 120, 8, .lit 1⟩] : List Write).all (hasWord (d1 0) wD0.S0) =
      true := by
  decide +kernel

theorem d0_kept : (([] : List Nat).all fun o => movedRe (d1 0) wD0.S0 o o) = true := by decide +kernel

/-- **`malloc(544)`**, from `u 0` to `p 1`. -/
theorem u0_call : callOk2 [] [(.rax, 50)] [] (u 0) (p 1) 8 wU0.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem u0_regs : wU0.S0.reg .rsp = some (.ptr 0 0) ∧ wU0.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem u0_un : (([(104, 24)] : List (Nat × Nat)).all fun q => untouched wU0.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
