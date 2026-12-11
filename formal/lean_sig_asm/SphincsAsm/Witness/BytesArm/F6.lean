module

public import SphincsAsm.Witness.BytesArm.F6P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.Hash.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.Hash.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem hash_ok :
    matchArmProgram hashBytes hashAddr Common.Hash.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 2 hash_count hash_len fun k hk =>
    match k, hk with
    | 0, _ => hash_chunk0
    | 1, _ => hash_chunk1
    | k + 2, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
