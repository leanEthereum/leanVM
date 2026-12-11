module

public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Chunks of `Sphincs.WotsLeaf.code` against its bytes

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

set_option maxRecDepth 100000 in
theorem wots_chunk0 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk1 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk2 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk3 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk4 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk5 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk6 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk7 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk8 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk9 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 9 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
