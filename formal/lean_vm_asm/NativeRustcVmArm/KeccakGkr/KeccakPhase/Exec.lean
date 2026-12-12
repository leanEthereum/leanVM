module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Code.Vm.KeccakPhase
public meta import NativeRustcVmArm.Code.Vm.KeccakPhase

/-!
# `keccak_phase`'s blocks, run by the symbolic executor

Region 0 is the 32-byte frame, below SP at entry and from SP in the epilogue.
Region 1 is the six table evaluations, at X2 on entry.
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakPhase

@[expose] public section

/-- At the entry: the frame below SP, the evaluations at X2. -/
def entryS : SState := init [(32, true), (15264, false)] (.ptr 0 32) [(.X2, .ptr 1 0)]
/-- After the call: the frame from SP. -/
def exitS : SState := init [(32, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 exitS

end NativeRustcVmArm.KeccakGkr.KeccakPhase
