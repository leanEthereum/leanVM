module

public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Chunks of `Sphincs.SphincsVerify.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem verify_chunk0 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk1 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk2 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk3 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk4 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk5 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk6 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk7 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk8 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk9 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 9 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
