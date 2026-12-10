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
theorem verify_chunk40 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk41 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk42 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk43 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 43 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk44 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk45 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk46 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verify_chunk47 : matchArmChunk verifyBytes verifyAddr Sphincs.SphincsVerify.code lk 32 47 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
