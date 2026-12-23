module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval
public meta import Bridge.NativeRustcVmX64.Code.Vm.PolyEval
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.PolyEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PolyEval NativeRustcVmX64.Field

@[expose] public section

abbrev entryS : SState := frameS 96

def slots : List (Nat × Reg64) :=
  [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

/-- The prologue's frame setup ends before the first store to the external result. -/
def enterFrame : List Directive := b0.take 11

def initResult : List Directive := b0.drop 11

/-- The output is addressed by R15, and also by RDI during initialization. -/
def initOutS : SState := init [104, 24] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

def coefficientS : SState := elemS 96 (.bin .add .W64 (.reg .r14) (.reg .r13)) 24

def outS : SState := init [104, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_enter := exec enterFrame entryS
sym_block run_init := exec initResult initOutS
sym_block run_b1 := exec b1 coefficientS
sym_block run_b2 := exec b2 outS
sym_block run_b3 := exec b3 (midS 96)

public theorem entry_facts : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after enterFrame entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after enterFrame entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after enterFrame entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (after enterFrame entryS).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem init_facts : keepsRegs initOutS (after initResult initOutS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after initResult initOutS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem b1_call : keepsRegs coefficientS (after b1 coefficientS) (freeRegs slots) = true ∧
    (after b1 coefficientS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b1 coefficientS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by native_decide

public theorem b2_facts : keepsRegs outS (after b2 outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b2 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem b3_restores : restores slots 96 (after b3 (midS 96)) = true ∧
    (after b3 (midS 96)).mem = [] := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by native_decide

end NativeRustcVmX64.Arrays.PolyEval
