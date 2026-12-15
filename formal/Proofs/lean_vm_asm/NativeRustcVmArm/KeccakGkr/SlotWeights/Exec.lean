module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.SlotWeights
public meta import Bridge.NativeRustcVmArm.Code.Vm.SlotWeights

/-! Symbolic blocks for `slot_weights`: build the segment kernel, then accumulate one row by lane. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SlotWeights

@[expose] public section

/-- The prologue's frame below the entry SP. -/
def entryS : SState := init [(368, true)] (.ptr 0 368)

/-- The frame after the prologue. -/
def bodyS : SState := init [(368, true)] (.ptr 0 0)

/-- The frame and the 64-element row that the kernel's consumer initializes. -/
def zeroS : SState := init [(368, true), (1536, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]

/-- Local frame and the current row element, with X29 pointing at its third limb. -/
def columnS : SState :=
  init [(368, true), (24, false)] (.ptr 0 0) [(.X29, .ptr 1 16)]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 bodyS
sym_block e2 := exec b2 zeroS
sym_block e3 := exec b3 bodyS
sym_block e4 := exec b4 bodyS
sym_block e5 := exec b5 bodyS
sym_block e6 := exec b6 bodyS
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 bodyS
sym_block e9 := exec b9 bodyS
sym_block e10 := exec b10 columnS
sym_block e11 := exec b11 columnS
sym_block e12 := exec b12 bodyS
sym_block e13 := exec b13 bodyS

end NativeRustcVmArm.KeccakGkr.SlotWeights
