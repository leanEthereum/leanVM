module

public import SphincsAsm.Witness.BytesArm.F2P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.Memset.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.Memset.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem memset_ok :
    matchArmProgram memsetBytes memsetAddr Common.Memset.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 1 memset_count memset_len fun k hk =>
    match k, hk with
    | 0, _ => memset_chunk0
    | k + 1, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
