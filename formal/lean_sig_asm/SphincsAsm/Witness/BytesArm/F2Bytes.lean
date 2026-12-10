module

public import SphincsAsm.Witness.BytesArm.Layout

/-!
# The bytes of `Common.Memset.code` in the ELF

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The 76 bytes at 0x2106f8. -/
def memsetBytes : ByteArray := ⟨#[72, 0, 0, 42, 31, 9, 64, 242, 224, 0, 0, 84, 226, 1, 0, 180, 232, 3, 0, 170, 66, 4, 0, 241, 1, 21, 0, 56, 193, 255, 255, 84, 10, 0, 0, 20, 34, 1, 0, 180, 40, 28, 0, 18, 233, 195, 0, 178, 8, 125, 9, 155, 233, 3, 31, 170, 8, 104, 41, 248, 41, 33, 0, 145, 63, 1, 2, 235, 163, 255, 255, 84, 192, 3, 95, 214]⟩

/-- The address of the bytes. -/
abbrev memsetAddr : Nat := 2164472

set_option maxRecDepth 100000 in
theorem memset_size : memsetBytes.size = 76 := by decide +kernel

set_option maxRecDepth 100000 in
theorem memset_count : memsetBytes.size = countArmInstrs Common.Memset.code * 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem memset_len : (Common.Memset.code).length ≤ 1 * 32 := by decide +kernel

end SphincsAsm.Witness.BytesArm

end
