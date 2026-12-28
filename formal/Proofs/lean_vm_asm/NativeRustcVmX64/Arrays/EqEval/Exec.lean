module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval
public meta import Bridge.NativeRustcVmX64.Code.Vm.EqEval
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.EqEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqEval NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 160

def slots : List (Nat × Reg64) :=
  [(152, .rbp), (144, .r15), (136, .r14), (128, .r13), (120, .r12), (112, .rbx)]

/-- Read the two inputs separately; their slices may alias. -/
def stageLeft : List Directive := b2.take 10

def stageRight : List Directive := (b2.drop 10).take 3

def callMul : List Directive := b2.drop 13

def leftS : SState := elemS 160 (.reg .r12) 0

def rightS : SState := elemS 160 (.reg .r14) 0

def outS : SState := init [168, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0)]

def storeResult : List Directive := b4.take 8

def returnResult : List Directive := b4.drop 8

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_left := exec stageLeft leftS
sym_block run_right := exec stageRight rightS
sym_block run_call := exec callMul leftS
sym_block run_b3 := exec b3 (init [])
sym_block run_store := exec storeResult outS
sym_block run_return := exec returnResult (midS 160)

public theorem b0_entry : (∀ p ∈ slots, p.1 + 8 ≤ 160 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 160) ∧
    (after b0 entryS).reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ 160 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 160) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem left_facts : keepsRegs leftS (after stageLeft leftS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after stageLeft leftS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) := by decide +kernel

public theorem right_facts : keepsAll rightS (after stageRight rightS) (freeRegs slots) = true ∧
    (after stageRight rightS).mem = [] := by decide +kernel

public theorem call_facts : keepsRegs leftS (after callMul leftS) (freeRegs slots) = true ∧
    (after callMul leftS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after callMul leftS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) := by decide +kernel

public theorem b3_keeps : keepsAll (init []) (after b3 (init [])) (freeRegs slots) = true := by decide +kernel

public theorem store_keeps : keepsRegs outS (after storeResult outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after storeResult outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by decide +kernel

public theorem return_restores : restores slots 160 (after returnResult (midS 160)) = true ∧
    (after returnResult (midS 160)).mem = [] := by decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 112 ≤ p.1 ∧ p.1 + 8 ≤ 160 := by decide

end NativeRustcVmX64.Arrays.EqEval
