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
theorem verify_chunk30 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk31 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk32 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 32 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk33 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 33 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk34 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk35 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk36 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk37 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 37 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk38 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk39 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 39 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
