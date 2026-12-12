module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Code.Vm.SlotWeights
public meta import NativeRustcVmArm.Code.Vm.SlotWeights

/-! Symbolic blocks for `slot_weights`: build the segment kernel, then accumulate one row by lane. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SlotWeights

@[expose] public section

/-- The prologue's frame below the entry SP. -/
def entryS : SState := init [(208, true)] (.ptr 0 208)

/-- The frame after the prologue. -/
def bodyS : SState := init [(208, true)] (.ptr 0 0)

/-- The frame and the 64-element row that the kernel's consumer initializes. -/
def zeroS : SState := init [(208, true), (1024, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- The `lane`-th slot in a group whose address is in the frame. -/
def laneSlotS (o : Nat) : SState :=
  init [(208, true), (16, false)] (.ptr 0 0) [] [] []
    [(.bin .add .W64 (.load 0 o 8) (.un (.shift .LSL 4) .W64 (.reg .X29)), (1, 0))]

/-- The two element loads of the inner loop, at byte index X26. -/
def innerS : SState :=
  init [(16, false), (16, false)] .sp [] [] []
    [(.bin .add .W64 (.reg .X21) (.reg .X26), (0, 0)),
      (.bin .add .W64 (.reg .X19) (.reg .X26), (1, 0))]

/-- The same row element, now addressed by X23. -/
def storeS : SState := init [(16, false)] .sp [(.X23, .ptr 0 0)]

def regsS : SState := init [] .sp

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 bodyS
sym_block e2 := exec b2 zeroS
sym_block e3 := exec b3 bodyS
sym_block e4 := exec b4 regsS
sym_block e5 := exec b5 (laneSlotS 64)
sym_block e6 := exec b6 bodyS
sym_block e7 := exec b7 (laneSlotS 32)
sym_block e8 := exec b8 bodyS
sym_block e9 := exec b9 bodyS
sym_block e10 := exec b10 innerS
sym_block e11 := exec b11 storeS
sym_block e12 := exec b12 bodyS
sym_block e13 := exec b13 bodyS

end NativeRustcVmArm.KeccakGkr.SlotWeights
