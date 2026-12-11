module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F1Bytes

/-!
# Words 0 to 18 of `Common.Memcpy.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem memcpy_w0 : WordOk memcpyBytes Common.Memcpy.code 0 0x2106ac 0x2a000028 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memcpy_w1 : WordOk memcpyBytes Common.Memcpy.code 1 0x2106b0 0x2a020108 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memcpy_w2 : WordOk memcpyBytes Common.Memcpy.code 2 0x2106b4 0xf240091f := by
  word_ok (apply Encodes.ands_imm _)

set_option maxRecDepth 100000 in
theorem memcpy_w3 : WordOk memcpyBytes Common.Memcpy.code 3 0x2106b8 0x54000100 := by
  word_ok (apply Encodes.b_cond .EQ)

set_option maxRecDepth 100000 in
theorem memcpy_w4 : WordOk memcpyBytes Common.Memcpy.code 4 0x2106bc 0xb40001c2 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem memcpy_w5 : WordOk memcpyBytes Common.Memcpy.code 5 0x2106c0 0xaa0003e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memcpy_w6 : WordOk memcpyBytes Common.Memcpy.code 6 0x2106c4 0x38401429 := by
  word_ok (apply Encodes.ldrb_post)

set_option maxRecDepth 100000 in
theorem memcpy_w7 : WordOk memcpyBytes Common.Memcpy.code 7 0x2106c8 0xf1000442 := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem memcpy_w8 : WordOk memcpyBytes Common.Memcpy.code 8 0x2106cc 0x38001509 := by
  word_ok (apply Encodes.strb_post)

set_option maxRecDepth 100000 in
theorem memcpy_w9 : WordOk memcpyBytes Common.Memcpy.code 9 0x2106d0 0x54ffffa1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem memcpy_w10 : WordOk memcpyBytes Common.Memcpy.code 10 0x2106d4 0x14000008 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem memcpy_w11 : WordOk memcpyBytes Common.Memcpy.code 11 0x2106d8 0xb40000e2 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem memcpy_w12 : WordOk memcpyBytes Common.Memcpy.code 12 0x2106dc 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memcpy_w13 : WordOk memcpyBytes Common.Memcpy.code 13 0x2106e0 0xf8686829 := by
  word_ok (apply Encodes.ldr64_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem memcpy_w14 : WordOk memcpyBytes Common.Memcpy.code 14 0x2106e4 0xf8286809 := by
  word_ok (apply Encodes.str64_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem memcpy_w15 : WordOk memcpyBytes Common.Memcpy.code 15 0x2106e8 0x91002108 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem memcpy_w16 : WordOk memcpyBytes Common.Memcpy.code 16 0x2106ec 0xeb02011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem memcpy_w17 : WordOk memcpyBytes Common.Memcpy.code 17 0x2106f0 0x54ffff83 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem memcpy_w18 : WordOk memcpyBytes Common.Memcpy.code 18 0x2106f4 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 0 to 18. -/
theorem memcpy_words0 :
    WordOk memcpyBytes Common.Memcpy.code 0 0x2106ac 0x2a000028 ∧
    WordOk memcpyBytes Common.Memcpy.code 1 0x2106b0 0x2a020108 ∧
    WordOk memcpyBytes Common.Memcpy.code 2 0x2106b4 0xf240091f ∧
    WordOk memcpyBytes Common.Memcpy.code 3 0x2106b8 0x54000100 ∧
    WordOk memcpyBytes Common.Memcpy.code 4 0x2106bc 0xb40001c2 ∧
    WordOk memcpyBytes Common.Memcpy.code 5 0x2106c0 0xaa0003e8 ∧
    WordOk memcpyBytes Common.Memcpy.code 6 0x2106c4 0x38401429 ∧
    WordOk memcpyBytes Common.Memcpy.code 7 0x2106c8 0xf1000442 ∧
    WordOk memcpyBytes Common.Memcpy.code 8 0x2106cc 0x38001509 ∧
    WordOk memcpyBytes Common.Memcpy.code 9 0x2106d0 0x54ffffa1 ∧
    WordOk memcpyBytes Common.Memcpy.code 10 0x2106d4 0x14000008 ∧
    WordOk memcpyBytes Common.Memcpy.code 11 0x2106d8 0xb40000e2 ∧
    WordOk memcpyBytes Common.Memcpy.code 12 0x2106dc 0xaa1f03e8 ∧
    WordOk memcpyBytes Common.Memcpy.code 13 0x2106e0 0xf8686829 ∧
    WordOk memcpyBytes Common.Memcpy.code 14 0x2106e4 0xf8286809 ∧
    WordOk memcpyBytes Common.Memcpy.code 15 0x2106e8 0x91002108 ∧
    WordOk memcpyBytes Common.Memcpy.code 16 0x2106ec 0xeb02011f ∧
    WordOk memcpyBytes Common.Memcpy.code 17 0x2106f0 0x54ffff83 ∧
    WordOk memcpyBytes Common.Memcpy.code 18 0x2106f4 0xd65f03c0 :=
  ⟨memcpy_w0, memcpy_w1, memcpy_w2, memcpy_w3, memcpy_w4, memcpy_w5, memcpy_w6, memcpy_w7,
    memcpy_w8, memcpy_w9, memcpy_w10, memcpy_w11, memcpy_w12, memcpy_w13, memcpy_w14, memcpy_w15,
    memcpy_w16, memcpy_w17, memcpy_w18⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.memcpy_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.memcpy_words0
