module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.InputLimbs
public meta import Bridge.NativeRustcVmArm.Code.Vm.InputLimbs

/-!
# `input_limbs`'s blocks, run by the symbolic executor

Region 0 is the 96-byte frame: the two interpolation inputs at `0` and `24`, the saved registers
from `48`. Region 1 is the public input at the entry (`b0`), the output in the last block (`b2`).
-/

namespace NativeRustcVmArm.Bus.InputLimbs

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InputLimbs

@[expose] public section

/-- At the entry: the frame below SP, the public input's four words at X1. -/
def entryS : SState := init [(96, true), (32, false)] (.ptr 0 96) [(.X1, .ptr 1 0)]
/-- In the frame, SP at its base. -/
def sF : SState := init [(96, true)] (.ptr 0 0)
/-- In the frame, the output at X20. -/
def outS : SState := init [(96, true), (72, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 sF
sym_block run_b2 := exec b2 outS

end NativeRustcVmArm.Bus.InputLimbs
