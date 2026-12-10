module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Common.Finalize.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 404 bytes at 0x213544. -/
def finalizeBytes : ByteArray := ⟨#[255, 3, 6, 209, 253, 123, 21, 169, 252, 87, 22, 169, 244, 79, 23, 169, 253, 67, 5, 145, 243, 3, 0, 170, 224, 3, 0, 145, 2, 25, 128, 82, 245, 3, 1, 170, 81, 244, 255, 151, 180, 170, 64, 249, 159, 38, 2, 241, 194, 9, 0, 84, 159, 34, 2, 241, 32, 10, 0, 84, 160, 35, 2, 209, 161, 34, 3, 145, 226, 3, 20, 170, 191, 127, 63, 169, 181, 35, 2, 209, 191, 127, 62, 169, 191, 127, 61, 169, 191, 127, 60, 169, 191, 127, 59, 169, 191, 127, 58, 169, 191, 127, 57, 169, 191, 127, 56, 169, 191, 131, 23, 248, 62, 244, 255, 151, 168, 106, 116, 56, 8, 1, 0, 82, 168, 106, 52, 56, 232, 3, 64, 169, 169, 243, 95, 56, 170, 175, 119, 169, 161, 131, 92, 248, 172, 183, 120, 169, 41, 1, 25, 82, 174, 191, 121, 169, 169, 243, 31, 56, 8, 1, 10, 202, 11, 0, 11, 202, 234, 3, 65, 169, 232, 47, 0, 169, 176, 199, 122, 169, 169, 203, 123, 169, 72, 1, 12, 202, 234, 51, 66, 169, 11, 0, 13, 202, 224, 3, 0, 145, 232, 47, 1, 169, 72, 1, 14, 202, 139, 1, 15, 202, 234, 51, 67, 169, 232, 47, 2, 169, 72, 1, 16, 202, 237, 43, 68, 169, 140, 1, 17, 202, 232, 51, 3, 169, 174, 35, 125, 169, 169, 1, 9, 202, 237, 47, 69, 169, 74, 1, 18, 202, 233, 43, 4, 169, 236, 39, 70, 169, 107, 1, 14, 202, 174, 43, 126, 169, 173, 1, 1, 202, 136, 1, 8, 202, 237, 47, 5, 169, 41, 1, 14, 202, 236, 47, 71, 169, 232, 39, 6, 169, 173, 35, 127, 169, 233, 67, 64, 249, 138, 1, 10, 202, 107, 1, 13, 202, 40, 1, 8, 202, 234, 47, 7, 169, 232, 67, 0, 249, 55, 254, 255, 151, 232, 39, 64, 169, 104, 38, 0, 169, 232, 43, 65, 169, 104, 42, 1, 169, 244, 79, 87, 169, 252, 87, 86, 169, 253, 123, 85, 169, 255, 3, 6, 145, 192, 3, 95, 214, 130, 0, 0, 176, 66, 160, 24, 145, 224, 3, 31, 170, 225, 3, 20, 170, 20, 254, 255, 151, 96, 255, 255, 176, 0, 32, 12, 145, 130, 0, 0, 176, 66, 224, 23, 145, 97, 12, 128, 82, 11, 254, 255, 151]⟩

/-- The address of the bytes. -/
abbrev finalizeAddr : Nat := 2176324

set_option maxRecDepth 100000 in
theorem finalize_size : finalizeBytes.size = 404 := by decide +kernel

set_option maxRecDepth 100000 in
theorem finalize_count : finalizeBytes.size = countArmInstrs Common.Finalize.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem finalize_len : (Common.Finalize.code).length ≤ 4 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
