module

public import SphincsAsm.Witness.BytesArm.F3P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Common.KeccakF.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Common.KeccakF.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem keccakF_ok :
    matchArmProgram keccakFBytes keccakFAddr Common.KeccakF.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 8 keccakF_count keccakF_len fun k hk =>
    match k, hk with
    | 0, _ => keccakF_chunk0
    | 1, _ => keccakF_chunk1
    | 2, _ => keccakF_chunk2
    | 3, _ => keccakF_chunk3
    | 4, _ => keccakF_chunk4
    | 5, _ => keccakF_chunk5
    | 6, _ => keccakF_chunk6
    | 7, _ => keccakF_chunk7
    | k + 8, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
