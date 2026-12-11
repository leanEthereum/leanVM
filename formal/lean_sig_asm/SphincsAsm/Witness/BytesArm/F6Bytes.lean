module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Common.Hash.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 236 bytes at 0x2132f0. -/
def hashBytes : ByteArray := ⟨#[255, 67, 6, 209, 253, 123, 21, 169, 252, 179, 0, 249, 246, 87, 23, 169, 244, 79, 24, 169, 253, 67, 5, 145, 244, 3, 2, 170, 8, 17, 128, 82, 182, 35, 2, 209, 245, 3, 1, 170, 243, 3, 0, 170, 2, 1, 2, 203, 192, 2, 20, 139, 225, 3, 31, 42, 255, 255, 11, 169, 255, 255, 10, 169, 255, 255, 9, 169, 255, 255, 8, 169, 240, 244, 255, 151, 160, 35, 2, 209, 225, 3, 21, 170, 226, 3, 20, 170, 217, 244, 255, 151, 200, 106, 116, 56, 169, 243, 95, 56, 224, 3, 0, 145, 8, 1, 0, 82, 200, 106, 52, 56, 41, 1, 25, 82, 170, 163, 119, 169, 169, 243, 31, 56, 234, 35, 0, 169, 169, 171, 120, 169, 233, 43, 1, 169, 168, 167, 121, 169, 232, 39, 2, 169, 168, 171, 122, 169, 232, 43, 3, 169, 168, 167, 123, 169, 232, 39, 4, 169, 168, 171, 124, 169, 232, 43, 5, 169, 168, 167, 125, 169, 232, 39, 6, 169, 168, 171, 126, 169, 169, 131, 95, 248, 232, 43, 7, 169, 233, 67, 0, 249, 236, 254, 255, 151, 232, 39, 64, 169, 104, 38, 0, 169, 232, 43, 65, 169, 104, 42, 1, 169, 244, 79, 88, 169, 252, 179, 64, 249, 246, 87, 87, 169, 253, 123, 85, 169, 255, 67, 6, 145, 192, 3, 95, 214]⟩

/-- The address of the bytes. -/
abbrev hashAddr : Nat := 2175728

set_option maxRecDepth 100000 in
theorem hash_size : hashBytes.size = 236 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hash_count : hashBytes.size = countArmInstrs Common.Hash.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hash_len : (Common.Hash.code).length ≤ 2 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
