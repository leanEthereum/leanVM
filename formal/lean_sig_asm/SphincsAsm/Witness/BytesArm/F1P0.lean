module

public import SphincsAsm.Witness.BytesArm.F1Bytes

/-!
# Chunks of `Common.Memcpy.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem memcpy_chunk0 : matchArmChunk memcpyBytes memcpyAddr Common.Memcpy.code lk 32 0 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
