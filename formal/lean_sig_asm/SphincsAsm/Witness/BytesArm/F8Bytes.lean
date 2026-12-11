module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Sphincs.TreeFold.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 368 bytes at 0x214488. -/
def treeBytes : ByteArray := ⟨#[253, 123, 186, 169, 252, 111, 1, 169, 250, 103, 2, 169, 248, 95, 3, 169, 246, 87, 4, 169, 244, 79, 5, 169, 253, 3, 0, 145, 255, 67, 8, 209, 104, 36, 64, 169, 244, 3, 5, 170, 106, 32, 64, 121, 88, 16, 64, 185, 245, 3, 4, 170, 90, 0, 64, 57, 246, 3, 1, 170, 247, 3, 31, 170, 224, 163, 0, 169, 72, 4, 64, 249, 249, 67, 1, 145, 243, 163, 0, 145, 92, 0, 128, 82, 233, 15, 0, 249, 27, 13, 192, 218, 234, 67, 0, 121, 42, 0, 128, 82, 232, 39, 65, 169, 74, 33, 215, 154, 235, 67, 64, 121, 224, 195, 2, 145, 225, 3, 31, 42, 2, 43, 128, 82, 250, 227, 1, 57, 95, 1, 24, 234, 232, 167, 2, 169, 235, 115, 0, 121, 104, 2, 149, 154, 171, 2, 147, 154, 9, 41, 64, 169, 8, 33, 64, 121, 251, 147, 7, 248, 232, 195, 0, 121, 233, 43, 5, 169, 105, 33, 64, 169, 252, 7, 2, 57, 255, 35, 8, 184, 40, 163, 1, 248, 8, 39, 215, 154, 247, 6, 0, 145, 41, 35, 1, 248, 105, 33, 64, 121, 8, 253, 65, 211, 41, 35, 2, 120, 233, 10, 192, 90, 8, 9, 192, 90, 233, 99, 8, 184, 232, 163, 8, 184, 100, 240, 255, 151, 224, 195, 2, 145, 225, 3, 22, 170, 66, 2, 128, 82, 153, 251, 255, 151, 224, 195, 2, 145, 225, 227, 1, 145, 194, 2, 128, 82, 149, 251, 255, 151, 224, 195, 2, 145, 225, 67, 1, 145, 130, 4, 128, 82, 145, 251, 255, 151, 224, 67, 2, 145, 225, 195, 2, 145, 232, 251, 255, 151, 232, 39, 73, 169, 159, 2, 23, 235, 234, 67, 65, 121, 181, 74, 0, 145, 232, 39, 1, 169, 234, 67, 0, 121, 65, 249, 255, 84, 232, 39, 65, 169, 234, 67, 64, 121, 235, 7, 64, 249, 104, 37, 0, 169, 106, 33, 0, 121, 255, 67, 8, 145, 244, 79, 69, 169, 246, 87, 68, 169, 248, 95, 67, 169, 250, 103, 66, 169, 252, 111, 65, 169, 253, 123, 198, 168, 192, 3, 95, 214]⟩

/-- The address of the bytes. -/
abbrev treeAddr : Nat := 2180232

set_option maxRecDepth 100000 in
theorem tree_size : treeBytes.size = 368 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree_count : treeBytes.size = countArmInstrs Sphincs.TreeFold.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree_len : (Sphincs.TreeFold.code).length ≤ 3 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
