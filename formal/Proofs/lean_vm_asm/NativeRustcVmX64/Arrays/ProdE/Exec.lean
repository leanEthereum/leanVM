module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.ProdE
public meta import Bridge.NativeRustcVmX64.Code.Vm.ProdE
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.ProdE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ProdE NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 112

def slots : List (Nat × Reg64) :=
  [(104, .r15), (96, .r14), (88, .r13), (80, .r12), (72, .rbx)]

def outS : SState := init [120, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

def storeResult : List Directive := b3.take 6

def returnResult : List Directive := b3.drop 6

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (midS 112)
sym_block run_b2 := exec b2 (init [])
sym_block run_store := exec storeResult outS
sym_block run_return := exec returnResult (midS 112)

public theorem b0_entry : (∀ p ∈ slots, p.1 + 8 ≤ 112 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b0 entryS).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem b1_call : keepsRegs (midS 112) (after b1 (midS 112)) (freeRegs slots) = true ∧
    (after b1 (midS 112)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b1 (midS 112)).mem, w.r = 0 ∧ w.off + w.n ≤ 72) := by native_decide

public theorem b2_keeps : keepsAll (init []) (after b2 (init [])) (freeRegs slots) = true := by native_decide

public theorem store_keeps : keepsRegs outS (after storeResult outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after storeResult outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem return_restores : restores slots 112 (after returnResult (midS 112)) = true ∧
    (after returnResult (midS 112)).mem = [] := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 72 ≤ p.1 ∧ p.1 + 8 ≤ 112 := by native_decide

end NativeRustcVmX64.Arrays.ProdE
