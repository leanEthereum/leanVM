module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate
public meta import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.EqEvalFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 160

def slots : List (Nat × Reg64) :=
  [(152, .rbp), (144, .r15), (136, .r14), (128, .r13), (120, .r12), (112, .rbx)]

def loopS : SState := elemS 160 (.reg .r14) 0

def outS : SState := init [168, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0)]

def storeResult : List Directive := b4.take 8

def returnResult : List Directive := b4.drop 8

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 loopS
sym_block run_b3 := exec b3 (init [])
sym_block run_store := exec storeResult outS
sym_block run_return := exec returnResult (midS 160)

public theorem b0_entry : (∀ p ∈ slots, p.1 + 8 ≤ 160 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 160) ∧
    (after b0 entryS).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ 160 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 160) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem b2_call : keepsRegs loopS (after b2 loopS) (freeRegs slots) = true ∧
    (after b2 loopS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b2 loopS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) := by native_decide

public theorem b3_keeps : keepsAll (init []) (after b3 (init [])) (freeRegs slots) = true := by native_decide

public theorem store_keeps : keepsRegs outS (after storeResult outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after storeResult outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem return_restores : restores slots 160 (after returnResult (midS 160)) = true ∧
    (after returnResult (midS 160)).mem = [] := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 112 ≤ p.1 ∧ p.1 + 8 ≤ 160 := by native_decide

end NativeRustcVmX64.Arrays.EqEvalFn
