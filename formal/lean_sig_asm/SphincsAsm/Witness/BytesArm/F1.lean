module

public import SphincsAsm.Witness.BytesArm.F1P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.Memcpy.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.Memcpy.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem memcpy_ok :
    matchArmProgram memcpyBytes memcpyAddr Common.Memcpy.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 1 memcpy_count memcpy_len fun k hk =>
    match k, hk with
    | 0, _ => memcpy_chunk0
    | k + 1, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
