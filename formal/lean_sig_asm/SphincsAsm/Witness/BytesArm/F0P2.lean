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
theorem verify_chunk20 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk21 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk22 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk23 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk24 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk25 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk26 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk27 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk28 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 28 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk29 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 29 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
