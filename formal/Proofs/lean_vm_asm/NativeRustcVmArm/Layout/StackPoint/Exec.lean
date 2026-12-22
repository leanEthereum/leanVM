module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.StackPoint
public meta import Bridge.NativeRustcVmArm.Code.Vm.StackPoint
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-!
`b0` saves the return address and X19 and checks the length. `b1` sets the tail address, `b2`
copies one EW from X8 to X5, `b3` calls `selector_point`, and `b4` and `b5` return.
-/

namespace NativeRustcVmArm.Layout.StackPoint

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.StackPoint
open NativeRustcVmArm.Arrays (calleeRegs inSlots keepsAll restores savedRegs)

@[expose] public section

/-- At the entry: the frame. -/
def entryS : SState := init [(16, true)] (.ptr 0 16)
/-- Registers only. -/
def regsS : SState := init [] .sp
/-- A cubic element at the source (X8) and the destination (X5). -/
def copyS : SState := init [(24, false), (24, false)] .sp [(.X5, .ptr 0 0), (.X8, .ptr 1 0)]
/-- At the epilogue: the frame. -/
def exitS : SState := init [(16, true)] (.ptr 0 0)

/-- The prologue's slots. -/
def slots : List (Nat × XReg) := [(0, .X30), (8, .X19)]

/-- The registers the body keeps. -/
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 copyS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 exitS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 16 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 16) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

public theorem b1_keeps : keepsAll regsS (after b1 regsS) keptRegs = true := by decide +kernel
public theorem b3_keeps : keepsAll regsS (after b3 regsS) keptRegs = true := by decide +kernel
public theorem b4_keeps : keepsAll regsS (after b4 regsS) keptRegs = true := by decide +kernel
public theorem b2_facts : keepsAll copyS { after b2 copyS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b2 copyS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ o ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (o + i) (after b2 copyS).mem = some (.load 1 o 8, i)) := by
  decide +kernel
public theorem b5_restores : restores slots 16 (after b5 exitS) = true ∧
    (after b5 exitS).mem = [] := by decide +kernel

end NativeRustcVmArm.Layout.StackPoint
