module

public import SphincsAsm.Witness.BytesArm.F8Bytes

/-!
# Chunks of `Sphincs.TreeFold.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem tree_chunk0 : matchArmChunk treeBytes treeAddr Sphincs.TreeFold.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tree_chunk1 : matchArmChunk treeBytes treeAddr Sphincs.TreeFold.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tree_chunk2 : matchArmChunk treeBytes treeAddr Sphincs.TreeFold.code lk 32 2 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
