module

public import Bridge.NativeRustcVmArm.Code.Vm.GluedEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.GluedEval
public import NativeRustcVmArm.Whir.MathFrame
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-! Symbolic blocks of the cubic glued evaluation. -/

namespace NativeRustcVmArm.Whir.GluedEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GluedEval

@[expose] public section

def entryS : SState := init [(192, true), (2576, false)] (.ptr 0 192) [(.X1, .ptr 1 0)]
def claimS : SState := init [(192, true), (2576, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def frameS : SState := init [(192, true)] (.ptr 0 0)
def retS : SState := init [(192, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def slots : List (Nat × XReg) :=
  [(128, .X30), (144, .X24), (152, .X23), (160, .X22), (168, .X21), (176, .X20), (184, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 claimS
sym_block run_b2 := exec b2 frameS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 retS
sym_block run_b7 := exec b7 (after b6 retS)

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 192 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by native_decide

public theorem b1_keeps : keepsRegs claimS (after b1 claimS) (freeRegs slots) = true ∧
    (after b1 claimS).mem = [] := by native_decide
public theorem b2_keeps : keepsRegs frameS (after b2 frameS) (freeRegs slots) = true ∧
    (after b2 frameS).mem = [] := by native_decide
public theorem b3_keeps : keepsRegs frameS (after b3 frameS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b3 frameS).mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 80 := by native_decide
public theorem b4_keeps : keepsRegs frameS (after b4 frameS) (freeRegs slots) = true ∧
    (after b4 frameS).mem = [] := by native_decide
public theorem b5_keeps : keepsRegs frameS (after b5 frameS) (freeRegs slots) = true ∧
    (after b5 frameS).mem = [] := by native_decide
public theorem b7_restores : restores slots 192 (after b7 (after b6 retS)) = true ∧
    ∀ w ∈ (after b7 (after b6 retS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by native_decide

end NativeRustcVmArm.Whir.GluedEval
