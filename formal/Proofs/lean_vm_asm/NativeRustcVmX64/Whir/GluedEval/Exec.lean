module

public import NativeRustcVmX64.Whir.MathFrame
public import Bridge.NativeRustcVmX64.Code.Vm.GluedEval
public meta import Bridge.NativeRustcVmX64.Code.Vm.GluedEval
public meta import NativeRustcVmX64.Whir.MathFrame

/-! Symbolic blocks of `glued_eval`: one frame for the equality, induced and scaled terms. -/

namespace NativeRustcVmX64.Whir.GluedEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GluedEval NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (keepsRegs freeRegs restores)

@[expose] public section

abbrev F : Nat := 208

def slots : List (Nat × Reg64) :=
  [(200, .rbp), (192, .r15), (184, .r14), (176, .r13), (168, .r12), (160, .rbx)]

def b0a : List Directive := b0.take 8
def b0b : List Directive := b0.drop 8
def b8a : List Directive := b8.take 2
def b8b : List Directive := b8.drop 2

def eqS : SState := init [216, 2576] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
def argS : SState := init [216, 2576] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def outS : SState := init [216, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 24 8, 1, 0)]
def tagS : SState := init [32] [(.rcx, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0a := exec b0a (frameS F)
sym_block run_b0b := exec b0b eqS
sym_block run_b1 := exec b1 argS
sym_block run_b2 := exec b2 (midS F)
sym_block run_b3 := exec b3 (midS F)
sym_block run_b4 := exec b4 (midS F)
sym_block run_b5 := exec b5 (midS F)
sym_block run_b6 := exec b6 outS
sym_block run_b8a := exec b8a tagS
sym_block run_b8b := exec b8b (midS F)

public theorem entry_facts :
    (∀ p ∈ slots, p.1 + 8 ≤ F ∧ ∀ i < 8,
      findWrite 0 (p.1 + i) (after b0a (frameS F)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0a (frameS F)).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0a (frameS F)).reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx], (after b0a (frameS F)).reg r = some (.reg r)) := by
  native_decide

public theorem freeRegs_nil : freeRegs slots = [] := by native_decide
public theorem slots_ok : ∀ q ∈ slots, 160 ≤ q.1 ∧ q.1 + 8 ≤ F := by native_decide

@[expose] public def CallFoot (s t : SState) : Prop :=
  keepsRegs s t (freeRegs slots) = true ∧ t.reg .rsp = some (.ptr 0 0) ∧
    ∀ w ∈ t.mem, w.r = 0 ∧ w.off + w.n ≤ 160

public theorem b0b_foot : CallFoot eqS (after b0b eqS) := by unfold CallFoot; native_decide
public theorem b1_foot : CallFoot argS (after b1 argS) := by unfold CallFoot; native_decide
public theorem b3_foot : CallFoot (midS F) (after b3 (midS F)) := by unfold CallFoot; native_decide
public theorem b4_foot : CallFoot (midS F) (after b4 (midS F)) := by unfold CallFoot; native_decide
public theorem b5_foot : CallFoot (midS F) (after b5 (midS F)) := by unfold CallFoot; native_decide

public theorem b6_foot : keepsRegs outS (after b6 outS) (.rsp :: freeRegs slots) = true ∧
    ∀ w ∈ (after b6 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by native_decide

public theorem b8a_foot : keepsRegs tagS (after b8a tagS) (.rsp :: freeRegs slots) = true ∧
    ∀ w ∈ (after b8a tagS).mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by native_decide

public theorem b8b_restores : restores slots F (after b8b (midS F)) = true ∧
    (after b8b (midS F)).mem = [] := by native_decide

end NativeRustcVmX64.Whir.GluedEval
