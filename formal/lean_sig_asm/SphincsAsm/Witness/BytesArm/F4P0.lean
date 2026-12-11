module

public import SphincsAsm.Witness.BytesArm.F4Bytes

/-!
# Chunks of `Common.Update.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem update_chunk0 : matchArmChunk updateBytes updateAddr Common.Update.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem update_chunk1 : matchArmChunk updateBytes updateAddr Common.Update.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem update_chunk2 : matchArmChunk updateBytes updateAddr Common.Update.code lk 32 2 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
