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
theorem verify_chunk10 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk11 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk12 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk13 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk14 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk15 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk16 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk17 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk18 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk19 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 19 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
