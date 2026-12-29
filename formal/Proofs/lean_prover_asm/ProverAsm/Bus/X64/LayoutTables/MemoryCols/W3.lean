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
# `Flushes::memory_cols`' walks: the third limb, `memory` and the return
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryCols ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr constW leafW keyW hasWord wroteLen)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wP2 := run code (jumpTable code) cuts (p 2).i (p 2).S

sym_walk wZ2 := run code (jumpTable code) cuts (z 2).i (z 2).S

sym_walk wA2 := run code (jumpTable code) cuts (a 2).i (a 2).S

sym_walk wI2 := run code (jumpTable code) cuts (i1 2).i (i1 2).S

sym_walk wJ2 := run code (jumpTable code) cuts (j1 2).i (j1 2).S

sym_walk wK2 := run code (jumpTable code) cuts (k1 2).i (k1 2).S

sym_walk wL2 := run code (jumpTable code) cuts (l1 2).i (l1 2).S

sym_walk wE2 := run code (jumpTable code) cuts (e1 2).i (e1 2).S

sym_walk wD2 := run code (jumpTable code) cuts (d1 2).i (d1 2).S

theorem p2_edge : edgeOk2 [] (p 2) (z 2) 8 wP2.S1 [] = true := by decide +kernel

theorem a2_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wA2.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem j2_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wJ2.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem l2_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wL2.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem e2_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wE2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **With a column**, from `z 2` to `a 2`. -/
theorem z2_col : edgeOk2 [] (z 2) (aN 2) 9 wZ2.S1 [(0, 0, 224), (8, 0, 544)] = true := by decide +kernel

theorem z2_un :
    (([(104, 24), (128, 24)] : List (Nat × Nat)).all fun q => untouched wZ2.S1 0 q.1 q.2) = true := by
  decide +kernel

/-- **No third column**, from `z 2` to `v`: `constant(0)` at the frame's 72, the others moved to 24 and 48. -/
theorem z2_none : edgeOk2 [] (z 2) v 1 wZ2.S0 [(0, 0, 224), (8, 0, 544)] = true := by decide +kernel

theorem z2_const : (formWr 0 72 8 ++ constW 8 (0, 0, 0)).all (hasWord (z 2) wZ2.S0) = true := by decide +kernel

theorem z2_len : wroteLen wZ2.S0 8 = true := by decide +kernel

theorem z2_moved : (([104, 128] : List Nat).all fun o => movedRe (z 2) wZ2.S0 o (o - 80)) = true := by decide +kernel

/-- **The column read and `malloc(8)`**, from `a 2` to `i1 2`. -/
theorem a2_call :
    callOk2 [(40, .load 7 0 8)] [(.rax, 51)] [] (a 2) (i1 2) 9 wA2.S0 [(0, 0, 224)] [] [] = true := by
  decide +kernel

theorem a2_regs : wA2.S0.reg .rsp = some (.ptr 0 0) ∧ wA2.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem i2_edge : edgeOk2 [] (i1 2) (j1 2) 9 wI2.S1 [] = true := by decide +kernel

/-- **The key and `malloc(544)`**, from `j1 2` to `k1 2`. -/
theorem j2_call :
    callOk2 [] [(.rax, 52)] [] (j1 2) (k1 2) 10 wJ2.S0 [(0, 0, 224), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem j2_regs : wJ2.S0.reg .rsp = some (.ptr 0 0) ∧ wJ2.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k2_edge : edgeOk2 [] (k1 2) (l1 2) 10 wK2.S1 [] = true := by decide +kernel

/-- **The leaf written**, from `l1 2` to `e1 2`. -/
theorem l2_edge :
    edgeOk2 [(41, .ptr 8 0), (42, .ptr 10 0)] (l1 2) (e1 2) 8 wL2.S0 [(10, 0, 544)] = true := by
  decide +kernel

theorem l2_node : ((leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord (l1 2) wL2.S0) = true := by decide +kernel

theorem l2_len : wroteLen wL2.S0 10 = true := by decide +kernel

/-- **The free of the zero leaf**, from `e1 2` to `d1 2`. -/
theorem e2_call : callOk2 [] [] [] (e1 2) (d1 2) 8 wE2.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e2_regs : wE2.S0.reg .rsp = some (.ptr 0 0) ∧ wE2.S0.reg .rdi = some (.var 41) := by decide +kernel

/-- **The three values** at the frame's 24, from `d1 2` to `v`. -/
theorem d2_edge : edgeOk2 [] (d1 2) v 1 wD2.S0 [(0, 0, 224)] = true := by decide +kernel

theorem d2_form :
    ([⟨0, 72, 8, .var 42⟩, ⟨0, 80, 8, .lit 0⟩, ⟨0, 88, 8, .lit 1⟩] : List Write).all (hasWord (d1 2) wD2.S0) =
      true := by
  decide +kernel

theorem d2_moved : (([104, 128] : List Nat).all fun o => movedRe (d1 2) wD2.S0 o (o - 80)) = true := by decide +kernel

sym_walk wV := run code (jumpTable code) cuts (v).i (v).S

sym_walk wW := run code (jumpTable code) cuts (w).i (w).S

sym_walk wX := run code (jumpTable code) cuts (x).i (x).S

/-- **`memory`**, from `v` to `w`. -/
theorem v_call : callOk2 [] [] [] v w 1 wV.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem v_regs :
    wV.S0.reg .rsp = some (.ptr 0 0) ∧ wV.S0.reg .rdi = some (.var 5) ∧
    wV.S0.reg .rsi = some (.var 4) ∧ wV.S0.reg .rdx = some (.var 3) ∧ wV.S0.reg .rcx = some (.ptr 0 24) := by
  decide +kernel

theorem v_un :
    (([(24, 24), (48, 24), (72, 24)] : List (Nat × Nat)).all fun q => untouched wV.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **The drop of the values**, from `w` to `x`. -/
theorem w_call : callOk2 [] [] [] w x 1 wW.S0 [(0, 0, 224)] [] [] = true := by decide +kernel

theorem w_regs : wW.S0.reg .rsp = some (.ptr 0 0) ∧ wW.S0.reg .rdi = some (.ptr 0 24) ∧
    wW.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem w_un : untouched wW.S0 0 24 72 = true := by decide +kernel

/-- **The return**. -/
theorem x_exit : exitOk 224 x.toCut wX.S0 (.var 16) [(0, 0, 224)] = true := by decide +kernel

theorem x_within : writesWithin wX.S0 [(0, 0, 224)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
