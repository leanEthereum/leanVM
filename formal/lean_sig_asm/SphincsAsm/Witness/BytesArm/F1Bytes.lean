module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Common.Memcpy.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 76 bytes at 0x2106ac. -/
def memcpyBytes : ByteArray := ⟨#[40, 0, 0, 42, 8, 1, 2, 42, 31, 9, 64, 242, 0, 1, 0, 84, 194, 1, 0, 180, 232, 3, 0, 170, 41, 20, 64, 56, 66, 4, 0, 241, 9, 21, 0, 56, 161, 255, 255, 84, 8, 0, 0, 20, 226, 0, 0, 180, 232, 3, 31, 170, 41, 104, 104, 248, 9, 104, 40, 248, 8, 33, 0, 145, 31, 1, 2, 235, 131, 255, 255, 84, 192, 3, 95, 214]⟩

/-- The address of the bytes. -/
abbrev memcpyAddr : Nat := 2164396

set_option maxRecDepth 100000 in
theorem memcpy_size : memcpyBytes.size = 76 := by decide +kernel

set_option maxRecDepth 100000 in
theorem memcpy_count : memcpyBytes.size = countArmInstrs Common.Memcpy.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem memcpy_len : (Common.Memcpy.code).length ≤ 1 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
