module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Powers
public meta import Bridge.NativeRustcVmX64.Code.Vm.Powers
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Powers NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 112

def slots : List (Nat × Reg64) :=
  [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def cellS : SState := elemS 112 (.bin .add .W64 (.reg .rbx) (.reg .rbp)) 0

def storePower : List Directive := b2.take 7

def callMul : List Directive := b2.drop 7

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_store := exec storePower cellS
sym_block run_call := exec callMul (midS 112)
sym_block run_b3 := exec b3 (midS 112)
sym_block run_b4 := exec b4 (midS 112)

public theorem b0_entry : (∀ p ∈ slots, p.1 + 8 ≤ 112 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b0 entryS).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ 112 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem store_keeps : keepsRegs cellS (after storePower cellS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after storePower cellS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem call_facts : keepsRegs (midS 112) (after callMul (midS 112)) (freeRegs slots) = true ∧
    (after callMul (midS 112)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after callMul (midS 112)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by native_decide

public theorem b3_keeps : keepsRegs (midS 112) (after b3 (midS 112)) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b3 (midS 112)).mem, w.r = 0 ∧ w.off + w.n ≤ 40) := by native_decide

public theorem b4_restores : restores slots 112 (after b4 (midS 112)) = true ∧
    (after b4 (midS 112)).mem = [] := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 64 ≤ p.1 ∧ p.1 + 8 ≤ 112 := by native_decide

end NativeRustcVmX64.Arrays.Powers
