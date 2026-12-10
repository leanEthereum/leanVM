module

public import SphincsAsm.Witness.BytesArm.F4P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.Update.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.Update.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem update_ok :
    matchArmProgram updateBytes updateAddr Common.Update.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 3 update_count update_len fun k hk =>
    match k, hk with
    | 0, _ => update_chunk0
    | 1, _ => update_chunk1
    | 2, _ => update_chunk2
    | k + 3, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
