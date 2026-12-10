module

public import SphincsAsm.Witness.BytesArm.F0P0
public import SphincsAsm.Witness.BytesArm.F0P1
public import SphincsAsm.Witness.BytesArm.F0P2
public import SphincsAsm.Witness.BytesArm.F0P3
public import SphincsAsm.Witness.BytesArm.F0P4
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Sphincs.SphincsVerify.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Sphincs.SphincsVerify.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem verify_ok :
    matchArmProgram verifyBytes verifyAddr Sphincs.SphincsVerify.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 48 verify_count verify_len fun k hk =>
    match k, hk with
    | 0, _ => verify_chunk0
    | 1, _ => verify_chunk1
    | 2, _ => verify_chunk2
    | 3, _ => verify_chunk3
    | 4, _ => verify_chunk4
    | 5, _ => verify_chunk5
    | 6, _ => verify_chunk6
    | 7, _ => verify_chunk7
    | 8, _ => verify_chunk8
    | 9, _ => verify_chunk9
    | 10, _ => verify_chunk10
    | 11, _ => verify_chunk11
    | 12, _ => verify_chunk12
    | 13, _ => verify_chunk13
    | 14, _ => verify_chunk14
    | 15, _ => verify_chunk15
    | 16, _ => verify_chunk16
    | 17, _ => verify_chunk17
    | 18, _ => verify_chunk18
    | 19, _ => verify_chunk19
    | 20, _ => verify_chunk20
    | 21, _ => verify_chunk21
    | 22, _ => verify_chunk22
    | 23, _ => verify_chunk23
    | 24, _ => verify_chunk24
    | 25, _ => verify_chunk25
    | 26, _ => verify_chunk26
    | 27, _ => verify_chunk27
    | 28, _ => verify_chunk28
    | 29, _ => verify_chunk29
    | 30, _ => verify_chunk30
    | 31, _ => verify_chunk31
    | 32, _ => verify_chunk32
    | 33, _ => verify_chunk33
    | 34, _ => verify_chunk34
    | 35, _ => verify_chunk35
    | 36, _ => verify_chunk36
    | 37, _ => verify_chunk37
    | 38, _ => verify_chunk38
    | 39, _ => verify_chunk39
    | 40, _ => verify_chunk40
    | 41, _ => verify_chunk41
    | 42, _ => verify_chunk42
    | 43, _ => verify_chunk43
    | 44, _ => verify_chunk44
    | 45, _ => verify_chunk45
    | 46, _ => verify_chunk46
    | 47, _ => verify_chunk47
    | k + 48, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
