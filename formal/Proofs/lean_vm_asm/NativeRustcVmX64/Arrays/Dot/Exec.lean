module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Dot
public meta import Bridge.NativeRustcVmX64.Code.Vm.Dot
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.Dot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Dot NativeRustcVmX64.Field

@[expose] public section

/-- The prologue reserves 40 local bytes after six pushes and before the call's return word. -/
abbrev entryS : SState := frameS 96

/-- Saved registers occupy the upper six words of the frame. -/
def slots : List (Nat × Reg64) :=
  [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

/-- The external result pointer is saved in frame word 16. -/
def outS : SState := init [104, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]

/-- Separate the stores to the result from the frame teardown. -/
def storeResult : List Directive := b6.take 5

def returnResult : List Directive := b6.drop 5

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (midS 96)
sym_block run_b3 := exec b3 (midS 96)
sym_block run_b4 := exec b4 (init [])
sym_block run_b5 := exec b5 (after b0 entryS)
sym_block run_store := exec storeResult outS
sym_block run_return := exec returnResult (midS 96)

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem b5_entry : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b5 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b5 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b5 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (after b5 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem b2_call : keepsRegs (midS 96) (after b2 (midS 96)) (freeRegs slots) = true ∧
    (after b2 (midS 96)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b2 (midS 96)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by decide +kernel

public theorem b3_keeps : keepsAll (midS 96) (after b3 (midS 96)) (freeRegs slots) = true ∧
    (after b3 (midS 96)).mem = [] := by decide +kernel

public theorem store_keeps : keepsRegs outS (after storeResult outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after storeResult outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by decide +kernel

public theorem return_restores : restores slots 96 (after returnResult (midS 96)) = true ∧
    (after returnResult (midS 96)).mem = [] := by decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by decide

end NativeRustcVmX64.Arrays.Dot
