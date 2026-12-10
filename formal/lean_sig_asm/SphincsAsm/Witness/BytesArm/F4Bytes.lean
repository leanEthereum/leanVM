module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Common.Update.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 360 bytes at 0x2133dc. -/
def updateBytes : ByteArray := ⟨#[253, 123, 188, 169, 248, 95, 1, 169, 246, 87, 2, 169, 244, 79, 3, 169, 253, 3, 0, 145, 244, 3, 0, 170, 0, 168, 64, 249, 243, 3, 2, 170, 245, 3, 1, 170, 151, 34, 3, 145, 24, 17, 128, 82, 4, 0, 0, 20, 115, 2, 22, 203, 181, 2, 22, 139, 115, 8, 0, 180, 8, 3, 0, 203, 127, 2, 8, 235, 118, 50, 136, 154, 193, 2, 0, 139, 63, 0, 0, 235, 99, 8, 0, 84, 63, 36, 2, 241, 34, 8, 0, 84, 224, 2, 0, 139, 225, 3, 21, 170, 226, 3, 22, 170, 154, 244, 255, 151, 136, 170, 64, 249, 0, 1, 22, 139, 31, 32, 2, 241, 128, 170, 0, 249, 161, 253, 255, 84, 136, 166, 76, 169, 129, 142, 64, 249, 144, 2, 64, 169, 138, 174, 77, 169, 140, 182, 78, 169, 8, 2, 8, 202, 9, 0, 9, 202, 144, 2, 65, 169, 136, 38, 0, 169, 142, 190, 79, 169, 145, 202, 80, 169, 8, 2, 10, 202, 10, 0, 11, 202, 224, 3, 20, 170, 137, 46, 66, 169, 136, 42, 1, 169, 40, 1, 12, 202, 106, 1, 13, 202, 137, 46, 67, 169, 136, 42, 2, 169, 141, 42, 69, 169, 40, 1, 14, 202, 140, 38, 68, 169, 107, 1, 15, 202, 173, 1, 1, 202, 136, 46, 3, 169, 142, 34, 82, 169, 140, 1, 17, 202, 41, 1, 18, 202, 140, 38, 4, 169, 139, 50, 70, 169, 74, 1, 14, 202, 142, 38, 83, 169, 141, 42, 5, 169, 104, 1, 8, 202, 139, 42, 71, 169, 140, 1, 14, 202, 136, 50, 6, 169, 141, 34, 84, 169, 105, 1, 9, 202, 139, 66, 64, 249, 74, 1, 13, 202, 104, 1, 8, 202, 137, 42, 7, 169, 136, 66, 0, 249, 148, 254, 255, 151, 224, 3, 31, 170, 159, 170, 0, 249, 188, 255, 255, 23, 224, 3, 20, 170, 244, 79, 67, 169, 246, 87, 66, 169, 248, 95, 65, 169, 253, 123, 196, 168, 192, 3, 95, 214, 130, 0, 0, 176, 66, 64, 24, 145, 115, 254, 255, 151]⟩

/-- The address of the bytes. -/
abbrev updateAddr : Nat := 2175964

set_option maxRecDepth 100000 in
theorem update_size : updateBytes.size = 360 := by decide +kernel

set_option maxRecDepth 100000 in
theorem update_count : updateBytes.size = countArmInstrs Common.Update.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem update_len : (Common.Update.code).length ≤ 3 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
