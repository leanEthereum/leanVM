module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase
public meta import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase

/-!
# `keccak_phase`'s blocks, run by the symbolic executor

Region 0 is the six table evaluations, at X2. The tail call leaves SP unchanged.
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakPhase

@[expose] public section

/-- The table evaluations at X2. -/
def entryS : SState := init [(24144, false)] .sp [(.X2, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS

end NativeRustcVmArm.KeccakGkr.KeccakPhase
