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
theorem wots_chunk10 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk11 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk12 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk13 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk14 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk15 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk16 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk17 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk18 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wots_chunk19 : matchArmChunk wotsBytes wotsAddr Sphincs.WotsLeaf.code lk 32 19 = true := by
  decide +kernel

end SphincsAsm.Witness.BytesArm

end
