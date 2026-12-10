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
theorem wots_chunk20 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk21 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk22 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk23 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk24 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk25 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk26 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk27 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 27 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
