module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.TablePhase
public meta import Bridge.NativeRustcVmArm.Code.Vm.TablePhase

/-!
# `table_phase`'s blocks, run by the symbolic executor

Region 0 is the 176-byte frame: the challenge at 8, three powers at 32, the target at 104
and saved registers at 128. The blocks call `squeeze`, `memset`, `powers`, `dot` and
`table_sumcheck`, then return.
-/

namespace NativeRustcVmArm.Tables.TablePhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TablePhase

@[expose] public section

/-- At the entry: the frame (region 0) below SP. -/
def entryS : SState := init [(176, true)] (.ptr 0 176)
/-- In the frame, SP at its base. -/
def sF : SState := init [(176, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 sF
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 sF
sym_block run_b5 := exec b5 sF

end NativeRustcVmArm.Tables.TablePhase
