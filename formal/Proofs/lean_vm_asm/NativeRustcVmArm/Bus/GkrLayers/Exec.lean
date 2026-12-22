module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.GkrLayers
public meta import Bridge.NativeRustcVmArm.Code.Vm.GkrLayers

/-!
# `gkr_layers`'s blocks, run by the symbolic executor

`entryS` has the 32-byte frame below SP. After `b0` checks for depth zero, `b1` builds the frame.
`headS` starts at the frame's base for each block of the loop and the framed exits.
-/

namespace NativeRustcVmArm.Bus.GkrLayers

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrLayers

@[expose] public section

/-- At the entry: the frame (region 0) below SP. -/
def entryS : SState := init [(32, true)] (.ptr 0 32)

/-- In the frame: region 0 at SP. -/
def headS : SState := init [(32, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 headS
sym_block run_b3 := exec b3 headS
sym_block run_b4 := exec b4 headS
sym_block run_b5 := exec b5 headS
sym_block run_b6 := exec b6 headS
sym_block run_b7 := exec b7 headS
sym_block run_b8 := exec b8 headS
sym_block run_b9 := exec b9 headS
sym_block run_b10 := exec b10 entryS
sym_block run_b11 := exec b11 headS
sym_block run_b12 := exec b12 headS
sym_block run_b13 := exec b13 headS

end NativeRustcVmArm.Bus.GkrLayers
