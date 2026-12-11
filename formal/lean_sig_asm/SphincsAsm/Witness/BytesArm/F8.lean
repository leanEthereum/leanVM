module

public import SphincsAsm.Witness.BytesArm.F8P0
public import Elf.Arm.ByteMachine.Match

/-!
# `matchArmProgram` accepts the bytes of `Sphincs.TreeFold.code`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- `matchArmProgram` accepts the bytes of `Sphincs.TreeFold.code` at their address, under the label table
of the layout, with no label left unresolved and no relaxed `ADRP` pair. -/
theorem tree_ok :
    matchArmProgram treeBytes treeAddr Sphincs.TreeFold.code lk (fun _ => false) false = .ok () :=
  matchArmStrict_iff.mp <| matchArmStrict_of_chunks 32 3 tree_count tree_len fun k hk =>
    match k, hk with
    | 0, _ => tree_chunk0
    | 1, _ => tree_chunk1
    | 2, _ => tree_chunk2
    | k + 3, h => absurd h (by omega)

end SphincsAsm.Witness.BytesArm

end
