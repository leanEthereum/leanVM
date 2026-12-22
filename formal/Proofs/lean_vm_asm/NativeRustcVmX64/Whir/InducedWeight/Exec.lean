module

public import NativeRustcVmX64.Whir.MathFrame
public import Bridge.NativeRustcVmX64.Code.Vm.InducedWeight
public meta import Bridge.NativeRustcVmX64.Code.Vm.InducedWeight
public meta import NativeRustcVmX64.Whir.MathFrame

/-! Symbolic blocks of `induced_weight` on the cubic field. The first 1232 frame bytes
hold the two tables, saved input pointers, current power and product, and spills. -/

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (keepsRegs keepsAll freeRegs restores)

@[expose] public section

abbrev F : Nat := 1280

def slots : List (Nat × Reg64) :=
  [(1272, .rbp), (1264, .r15), (1256, .r14), (1248, .r13), (1240, .r12), (1232, .rbx)]

def b0a : List Directive := b0.take 8
def b0b : List Directive := b0.drop 8

def qS : SState := init [1288, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def argS : SState := init [1288, 8] [(.rsp, .ptr 0 8)] [] [] [(.ptr 0 1288, 1, 0)]

def xyS : SState := init [24, 8] [(.r14, .ptr 0 0), (.r12, .ptr 1 0)]

def outS : SState := init [1288, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 64 8, 1, 0)]
def tagS : SState := init [32] [(.r14, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0a := exec b0a (frameS F)
sym_block run_b0b := exec b0b (midS F)
sym_block run_b1 := exec b1 (midS F)
sym_block run_b2 := exec b2 (gotMidS F "memcpy")
sym_block run_b3 := exec b3 (midS F)
sym_block run_b4 := exec b4 (midS F)
sym_block run_b6 := exec b6 (midS F)
sym_block run_b7 := exec b7 (midS F)
sym_block run_b8 := exec b8 qS
sym_block run_b9 := exec b9 argS
sym_block run_b10 := exec b10 (midS F)
sym_block run_b11a := exec (b11.take 9) (midS F)
sym_block run_b11b := exec ((b11.drop 9).take 4) xyS
sym_block run_b11c := exec (b11.drop 13) (midS F)
sym_block run_b12 := exec b12 (midS F)
sym_block run_b13 := exec b13 (midS F)
sym_block run_b14 := exec b14 (midS F)
sym_block run_b15 := exec b15 (midS F)
sym_block run_b16 := exec b16 (midS F)
sym_block run_b18 := exec b18 (midS F)
sym_block run_b19 := exec b19 outS
sym_block run_b20a := exec (b20.take 2) tagS
sym_block run_b20b := exec (b20.drop 2) (midS F)

public theorem entry_facts :
    (∀ p ∈ slots, p.1 + 8 ≤ F ∧ ∀ i < 8,
      findWrite 0 (p.1 + i) (after b0a (frameS F)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0a (frameS F)).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0a (frameS F)).reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], (after b0a (frameS F)).reg r = some (.reg r)) := by
  native_decide

public theorem freeRegs_nil : freeRegs slots = [] := by native_decide
public theorem slots_ok : ∀ q ∈ slots, 1232 ≤ q.1 ∧ q.1 + 8 ≤ F := by native_decide

@[expose] public def CallFoot (s t : SState) : Prop :=
  keepsRegs s t (freeRegs slots) = true ∧ t.reg .rsp = some (.ptr 0 0) ∧
    ∀ w ∈ t.mem, w.r = 0 ∧ w.off + w.n ≤ 1232

public theorem b0b_foot : CallFoot (midS F) (after b0b (midS F)) := by unfold CallFoot; native_decide
public theorem b2_foot : CallFoot (gotMidS F "memcpy") (after b2 (gotMidS F "memcpy")) := by unfold CallFoot; native_decide

end NativeRustcVmX64.Whir.InducedWeight
