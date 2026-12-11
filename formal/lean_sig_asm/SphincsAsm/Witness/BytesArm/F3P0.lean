module

public import SphincsAsm.Witness.BytesArm.F3Bytes

/-!
# Chunks of `Common.KeccakF.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem keccakF_chunk0 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk1 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk2 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk3 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk4 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk5 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk6 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakF_chunk7 : matchArmChunk keccakFBytes keccakFAddr Common.KeccakF.code lk 32 7 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
