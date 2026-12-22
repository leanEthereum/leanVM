module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.PublicInputPhase
public meta import Bridge.NativeRustcVmArm.Code.Vm.PublicInputPhase

/-!
# `public_input_phase`'s blocks, run by the symbolic executor

Region 0 is the 896-byte frame: the challenge at 8, the point at 32, the interpolated
value at 776, the interpolation inputs at 800, and saved registers at 848 and above.
The interpolation blocks use region 1 for the digest at X21.
-/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase

@[expose] public section

/-- At the entry: the frame (region 0) below SP. -/
def entryS : SState := init [(896, true)] (.ptr 0 896)
/-- In the frame, SP at its base. -/
def sF : SState := init [(896, true)] (.ptr 0 0)
/-- In the frame, the public input at X21 (region 1). -/
def pubS : SState := init [(896, true), (32, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 sF
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 pubS
sym_block run_b5 := exec b5 sF
sym_block run_b6 := exec b6 sF
sym_block run_b7 := exec b7 pubS
sym_block run_b8 := exec b8 sF
sym_block run_b9 := exec b9 sF
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 sF

end NativeRustcVmArm.Tables.PublicInputPhase
