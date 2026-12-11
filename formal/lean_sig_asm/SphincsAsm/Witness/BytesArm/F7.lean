module

public import SphincsAsm.Witness.BytesArm.F7P0
public import SphincsAsm.Witness.BytesArm.F7P1
public import SphincsAsm.Witness.BytesArm.F7P2
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Sphincs.WotsLeaf.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Sphincs.WotsLeaf.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem wots_ok :
    matchArmProgram wotsBytes wotsAddr Sphincs.WotsLeaf.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 28 wots_count wots_len fun k hk =>
    match k, hk with
    | 0, _ => wots_chunk0
    | 1, _ => wots_chunk1
    | 2, _ => wots_chunk2
    | 3, _ => wots_chunk3
    | 4, _ => wots_chunk4
    | 5, _ => wots_chunk5
    | 6, _ => wots_chunk6
    | 7, _ => wots_chunk7
    | 8, _ => wots_chunk8
    | 9, _ => wots_chunk9
    | 10, _ => wots_chunk10
    | 11, _ => wots_chunk11
    | 12, _ => wots_chunk12
    | 13, _ => wots_chunk13
    | 14, _ => wots_chunk14
    | 15, _ => wots_chunk15
    | 16, _ => wots_chunk16
    | 17, _ => wots_chunk17
    | 18, _ => wots_chunk18
    | 19, _ => wots_chunk19
    | 20, _ => wots_chunk20
    | 21, _ => wots_chunk21
    | 22, _ => wots_chunk22
    | 23, _ => wots_chunk23
    | 24, _ => wots_chunk24
    | 25, _ => wots_chunk25
    | 26, _ => wots_chunk26
    | 27, _ => wots_chunk27
    | k + 28, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
