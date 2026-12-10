module

public import SphincsAsm.Witness.BytesArm.F5Bytes

/-!
# Chunks of `Common.Finalize.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem finalize_chunk0 : matchArmChunk finalizeBytes finalizeAddr Common.Finalize.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem finalize_chunk1 : matchArmChunk finalizeBytes finalizeAddr Common.Finalize.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem finalize_chunk2 : matchArmChunk finalizeBytes finalizeAddr Common.Finalize.code lk 32 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem finalize_chunk3 : matchArmChunk finalizeBytes finalizeAddr Common.Finalize.code lk 32 3 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
