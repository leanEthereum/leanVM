module

public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled
public meta import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `FormBuf::add_scaled`'s blocks, run by the symbolic executor

`b0` returns immediately for an empty slice. Otherwise `b1` builds the frame; each iteration
multiplies the weight and coefficient into a local (`b2`) and calls `add_term` (`b3`).
`b4` tests the add, `b5` advances the iterator on success, and `b6` returns.
-/

namespace NativeRustcVmArm.Layout.FormBufAddScaled

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FormBufAddScaled NativeRustcVmArm.Arrays

@[expose] public section

/-- At the entry: the frame. -/
def entryS : SState := init [(80, true)] (.ptr 0 80)
/-- Registers only. -/
def regsS : SState := init [] .sp
/-- The frame for both calls and the epilogue. -/
def exitS : SState := init [(80, true)] (.ptr 0 0)

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(32, .X30), (48, .X22), (56, .X21), (64, .X20), (72, .X19)]

/-- The callee-saved registers no slot holds. -/
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b7 := exec b7 (after b0 entryS)
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 exitS
sym_block run_b3 := exec b3 exitS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 exitS

public theorem b1_frame : (∀ p ∈ slots, p.1 + 8 ≤ 80 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false →
      (after b1 (after b0 entryS)).reg r = some (.reg r)) := by
  decide +kernel

public theorem b7_keeps : keeps entryS (after b7 (after b0 entryS)) = true ∧
    (after b7 (after b0 entryS)).mem = [] := by decide +kernel

public theorem b2_keeps : keepsAll exitS (after b2 exitS) keptRegs = true := by decide +kernel
public theorem b3_keeps : keepsAll exitS (after b3 exitS) keptRegs = true := by decide +kernel
public theorem b4_keeps : keepsAll regsS (after b4 regsS) keptRegs = true := by decide +kernel
public theorem b5_keeps : keepsAll regsS (after b5 regsS) keptRegs = true := by decide +kernel
public theorem b6_restores : restores slots 80 (after b6 exitS) = true ∧ (after b6 exitS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Layout.FormBufAddScaled
