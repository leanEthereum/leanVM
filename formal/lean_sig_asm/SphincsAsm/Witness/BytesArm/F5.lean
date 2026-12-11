module

public import SphincsAsm.Witness.BytesArm.F5P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.Finalize.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.Finalize.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem finalize_ok :
    matchArmProgram finalizeBytes finalizeAddr Common.Finalize.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 4 finalize_count finalize_len fun k hk =>
    match k, hk with
    | 0, _ => finalize_chunk0
    | 1, _ => finalize_chunk1
    | 2, _ => finalize_chunk2
    | 3, _ => finalize_chunk3
    | k + 4, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
