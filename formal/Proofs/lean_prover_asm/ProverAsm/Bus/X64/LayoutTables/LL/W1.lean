module

public import ProverAsm.Bus.X64.LayoutTables.LL.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.LL.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `layout_limb`'s walks: the entry and `a`'s two forms

The walk from the entry (to `a = b`, to `b`'s form alone, or `malloc(8)`), and, with `a` set, the walks that build
`col(a, 0)` and `prod(flag, a, 0)` from two `malloc`s each, inline, each a record on the frame; with their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-- The smaller and the larger of `x` and `y`, as the code's `cmov`s compute them. -/
def minS (x y : Sym) : Sym := .ite (.cmp .ult .W64 x y) x y
def maxS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y

/-- The larger of `x` and `y`, as `cmovbe` computes it. -/
def maxB (x y : Sym) : Sym := .ite (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) y x

/-! ## The entry -/

sym_walk wE := run code jt cuts entry.i entry.S

theorem e_k0 : edgeOk2 σE entry kP 7 wE.S0 [(0, 0, 544)] = true := by decide +kernel
theorem e_k2 : edgeOk2 σE entry kP 7 wE.S2 [(0, 0, 544)] = true := by decide +kernel
theorem e_b : edgeOk2 σE entry (bP false) 7 wE.S1 [(0, 0, 544)] = true := by decide +kernel
theorem e_regs : wE.S3.reg .rsp = some (.ptr 0 0) ∧ wE.S3.reg .rdi = some (.lit 8) := by decide +kernel
theorem e_call : callOk2 σE [(.rax, 50)] [] entry aM1 7 wE.S3 [(0, 0, 544)] [] [] = true := by decide +kernel

/-! ## `col(a, 0)` -/

sym_walk wAM1 := run code jt cuts aM1.i aM1.S

theorem am1_edge : edgeOk2 [] aM1 aN1 7 wAM1.S1 [] = true := by decide +kernel
theorem am1_within : writesWithin wAM1.S1 [] = true := by decide +kernel

sym_walk wAN1 := run code jt cuts aN1.i aN1.S

theorem an1_regs : wAN1.S0.reg .rsp = some (.ptr 0 0) ∧ wAN1.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem an1_call : callOk2 [] [(.rax, 51)] [] aN1 aM2 8 wAN1.S0 [(0, 0, 544), (7, 0, 8)] [] [] = true := by
  decide +kernel

sym_walk wAM2 := run code jt cuts aM2.i aM2.S

theorem am2_edge : edgeOk2 [] aM2 aN2 8 wAM2.S1 [] = true := by decide +kernel
theorem am2_within : writesWithin wAM2.S1 [] = true := by decide +kernel

sym_walk wAN2 := run code jt cuts aN2.i aN2.S

theorem an2_edge : edgeOk2 [] aN2 aP1 7 wAN2.S0 [(0, 0, 544), (8, 0, 544)] = true := by decide +kernel
theorem an2_inline : (formW 168 8 ++ (leafW 8 7 1).take 7 ++ keyW 7 [.var 25]).all (hasWord aN2 wAN2.S0) = true := by
  decide +kernel
theorem an2_len : wroteLen wAN2.S0 8 = true := by decide +kernel

/-! ## `prod(flag, a, 0)` -/

sym_walk wAP1 := run code jt cuts aP1.i aP1.S

theorem ap1_regs : wAP1.S0.reg .rsp = some (.ptr 0 0) ∧ wAP1.S0.reg .rdi = some (.lit 16) := by decide +kernel
theorem ap1_call : callOk2 [] [(.rax, 52)] [] aP1 aM3 7 wAP1.S0 [(0, 0, 544)] [] [] = true := by decide +kernel
theorem ap1_un : untouched wAP1.S0 0 168 24 = true := by decide +kernel

sym_walk wAM3 := run code jt cuts aM3.i aM3.S

theorem am3_edge : edgeOk2 [] aM3 aN3 7 wAM3.S1 [] = true := by decide +kernel
theorem am3_within : writesWithin wAM3.S1 [] = true := by decide +kernel

sym_walk wAN3 := run code jt cuts aN3.i aN3.S

theorem an3_regs : wAN3.S0.reg .rsp = some (.ptr 0 0) ∧ wAN3.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem an3_call : callOk2 [(55, minS (.var 25) (.var 9)), (56, maxB (.var 25) (.var 9))] [(.rax, 53)] [] aN3 aM4 8
    wAN3.S0 [(0, 0, 544), (7, 0, 16)] [] [] = true := by
  decide +kernel
theorem an3_un : untouched wAN3.S0 0 168 24 = true := by decide +kernel

sym_walk wAM4 := run code jt cuts aM4.i aM4.S

theorem am4_edge : edgeOk2 [] aM4 aN4 8 wAM4.S1 [] = true := by decide +kernel
theorem am4_within : writesWithin wAM4.S1 [] = true := by decide +kernel

sym_walk wAN4 := run code jt cuts aN4.i aN4.S

theorem an4_edge : edgeOk2 [] aN4 aP2 7 wAN4.S0 [(0, 0, 544), (8, 0, 544)] = true := by decide +kernel
theorem an4_inline : (formW 48 8 ++ (leafW 8 7 2).take 7 ++ keyW 7 [.var 55, .var 56]).all (hasWord aN4 wAN4.S0) =
    true := by
  decide +kernel
theorem an4_len : wroteLen wAN4.S0 8 = true := by decide +kernel
theorem an4_un : untouched wAN4.S0 0 168 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.LL
