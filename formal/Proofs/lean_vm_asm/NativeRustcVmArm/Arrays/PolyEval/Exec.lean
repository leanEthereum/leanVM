module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.PolyEval
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Whir.MathFrame

namespace NativeRustcVmArm.Arrays.PolyEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PolyEval

@[expose] public section

/-- The prologue's saved registers, above the 24-byte multiply result at offset 8. -/
def slots : List (Nat × XReg) :=
  [(32, .X30), (40, .X25), (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

/-- The frame and the indirect accumulator, which is also the output. -/
def entryS : SState := init [(96, true), (24, false)] (.ptr 0 96) [(XReg.X0, .ptr 1 0)]

/-- The frame and the next coefficient; X22 points to the coefficient's high limb. -/
def coeffS : SState := init [(96, true), (24, false)] (.ptr 0 0) [(XReg.X22, .ptr 1 16)]

/-- The multiply result in the frame and the accumulator to update. -/
def updateS : SState := init [(96, true), (24, false)] (.ptr 0 0) [(XReg.X20, .ptr 1 0)]

/-- The epilogue needs only the frame. -/
def exitS : SState := init [(96, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 coeffS
sym_block run_b2 := exec b2 updateS
sym_block run_b3 := exec b3 exitS

public theorem b0_slots : ∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
    ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by native_decide

public theorem b0_regs : ∀ r ∈ Whir.freeRegs slots, (after b0 entryS).reg r = some (.reg r) := by native_decide

public theorem b0_writes : ∀ w ∈ (after b0 entryS).mem,
    (w.r = 0 ∧ w.off + w.n ≤ 96) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

public theorem b1_keeps : Whir.keepsRegs coeffS (after b1 coeffS) (Whir.freeRegs slots) = true ∧
    (after b1 coeffS).mem = [] := by native_decide

public theorem b2_keeps : Whir.keepsRegs updateS (after b2 updateS) (Whir.freeRegs slots) = true ∧
    ∀ w ∈ (after b2 updateS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide

public theorem b3_restores : restores slots 96 (after b3 exitS) = true := by native_decide

end NativeRustcVmArm.Arrays.PolyEval
