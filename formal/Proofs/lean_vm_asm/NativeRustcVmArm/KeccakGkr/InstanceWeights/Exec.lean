module

public import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights
public import NativeRustcVmArm.KeccakGkr.InstanceWeights.Mask
public meta import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights
public meta import NativeRustcVmArm.KeccakGkr.InstanceWeights.Mask
import Mathlib.Tactic.IntervalCases

/-! Symbolic blocks of `instance_weights`: the powers table and the counted mask loops. -/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InstanceWeights
open NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck

@[expose] public section

abbrev frameBytes : Nat := 1040
abbrev bufOff : Nat := 584
abbrev dataOff : Nat := 592

/-- The prologue's frame below the caller's SP. -/
def entryS : SState := init [(frameBytes, true)] (.ptr 0 frameBytes)

/-- No register assumptions beyond the frame pointer. -/
def bodyS : SState := init [(frameBytes, true)] (.ptr 0 0)

/-- The embedding table is the second region with its actual assembly label. -/
def headS : SState := init [(frameBytes, true), (128, false)] (.ptr 0 0)
  [(.X22, .ptr 0 powOff)] [(itemLabel .rmfeEmbed, 1)]

/-- One mask iteration: region 0 contains the powers, region 1 the masks, and region 2
is just the destination element for this iteration. -/
def outerS : SState := init [(bufOff, false), (128, false), (24, false)] .sp
  [(.X8, .ptr 1 0), (.X9, .ptr 0 32), (.X10, .lit 1), (.X12, .lit 2), (.X21, .lit 24)] []
  [(.reg .X11, 16)] [(.bin .add .W64 (.bin .mul .W64 (.reg .X11) (.lit 24)) (.reg .X20), (2, 0))]

/-- After loading the mask and accumulating `n` pairs of powers. -/
def it : Nat → SState
  | 0 => after b4 outerS
  | n + 1 => after b5 (it n)

/-- Branch back unless all sixteen masks have been processed. -/
def moreMasks : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .X11) (.lit 1)) (.lit 16))

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 bodyS
sym_block e2 := exec b2 bodyS
sym_block e3 := exec b3 headS
sym_block e4 := exec b4 outerS
sym_block l0 := exec b5 (it 0)
sym_block l1 := exec b5 (it 1)
sym_block l2 := exec b5 (it 2)
sym_block l3 := exec b5 (it 3)
sym_block l4 := exec b5 (it 4)
sym_block l5 := exec b5 (it 5)
sym_block l6 := exec b5 (it 6)
sym_block l7 := exec b5 (it 7)
sym_block l8 := exec b5 (it 8)
sym_block l9 := exec b5 (it 9)
sym_block l10 := exec b5 (it 10)
sym_block l11 := exec b5 (it 11)
sym_block e6 := exec b6 (it 12)
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 bodyS

public section

theorem it_zero : it 0 = after b4 outerS := rfl

/-- One pair of powers takes the back edge unless it is the twelfth pair. -/
theorem loop_exec {j : Nat} (hj : j < 12) :
    exec b5 (it j) = some (it (j + 1), .cond (.lit (j != 11)) NativeRustcVmArm.Vm.InstanceWeights.label_2) := by
  show exec b5 (it j) = some (after b5 (it j), _)
  interval_cases j
  · rw [after_eq l0]; exact l0
  · rw [after_eq l1]; exact l1
  · rw [after_eq l2]; exact l2
  · rw [after_eq l3]; exact l3
  · rw [after_eq l4]; exact l4
  · rw [after_eq l5]; exact l5
  · rw [after_eq l6]; exact l6
  · rw [after_eq l7]; exact l7
  · rw [after_eq l8]; exact l8
  · rw [after_eq l9]; exact l9
  · rw [after_eq l10]; exact l10
  · rw [after_eq l11]; exact l11

theorem store_exec : exec b6 (it 12) = some (after b6 (it 12), .cond moreMasks label_1) := by
  rw [after_eq e6]; exact e6

theorem storeWords : ∀ d ∈ [0, 8, 16], wordW 2 d (after b6 (it 12)).mem = some (outExpr d) := by
  rw [after_eq e6]
  decide +kernel

theorem storeLocal : ∀ w ∈ (after b6 (it 12)).mem, w.r = 2 ∧ w.off + w.n ≤ 24 := by
  rw [after_eq e6]
  decide +kernel

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
