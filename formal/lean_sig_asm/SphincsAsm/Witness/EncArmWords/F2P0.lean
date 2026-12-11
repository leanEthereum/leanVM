module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F2Bytes

/-!
# Words 0 to 18 of `Common.Memset.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem memset_w0 : WordOk memsetBytes Common.Memset.code 0 0x2106f8 0x2a000048 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memset_w1 : WordOk memsetBytes Common.Memset.code 1 0x2106fc 0xf240091f := by
  word_ok (apply Encodes.ands_imm _)

set_option maxRecDepth 100000 in
theorem memset_w2 : WordOk memsetBytes Common.Memset.code 2 0x210700 0x540000e0 := by
  word_ok (apply Encodes.b_cond .EQ)

set_option maxRecDepth 100000 in
theorem memset_w3 : WordOk memsetBytes Common.Memset.code 3 0x210704 0xb40001e2 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem memset_w4 : WordOk memsetBytes Common.Memset.code 4 0x210708 0xaa0003e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memset_w5 : WordOk memsetBytes Common.Memset.code 5 0x21070c 0xf1000442 := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem memset_w6 : WordOk memsetBytes Common.Memset.code 6 0x210710 0x38001501 := by
  word_ok (apply Encodes.strb_post)

set_option maxRecDepth 100000 in
theorem memset_w7 : WordOk memsetBytes Common.Memset.code 7 0x210714 0x54ffffc1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem memset_w8 : WordOk memsetBytes Common.Memset.code 8 0x210718 0x1400000a := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem memset_w9 : WordOk memsetBytes Common.Memset.code 9 0x21071c 0xb4000122 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem memset_w10 : WordOk memsetBytes Common.Memset.code 10 0x210720 0x12001c28 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem memset_w11 : WordOk memsetBytes Common.Memset.code 11 0x210724 0xb200c3e9 := by
  word_ok (apply Encodes.orr_imm _)

set_option maxRecDepth 100000 in
theorem memset_w12 : WordOk memsetBytes Common.Memset.code 12 0x210728 0x9b097d08 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem memset_w13 : WordOk memsetBytes Common.Memset.code 13 0x21072c 0xaa1f03e9 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem memset_w14 : WordOk memsetBytes Common.Memset.code 14 0x210730 0xf8296808 := by
  word_ok (apply Encodes.str64_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem memset_w15 : WordOk memsetBytes Common.Memset.code 15 0x210734 0x91002129 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem memset_w16 : WordOk memsetBytes Common.Memset.code 16 0x210738 0xeb02013f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem memset_w17 : WordOk memsetBytes Common.Memset.code 17 0x21073c 0x54ffffa3 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem memset_w18 : WordOk memsetBytes Common.Memset.code 18 0x210740 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 0 to 18. -/
theorem memset_words0 :
    WordOk memsetBytes Common.Memset.code 0 0x2106f8 0x2a000048 ∧
    WordOk memsetBytes Common.Memset.code 1 0x2106fc 0xf240091f ∧
    WordOk memsetBytes Common.Memset.code 2 0x210700 0x540000e0 ∧
    WordOk memsetBytes Common.Memset.code 3 0x210704 0xb40001e2 ∧
    WordOk memsetBytes Common.Memset.code 4 0x210708 0xaa0003e8 ∧
    WordOk memsetBytes Common.Memset.code 5 0x21070c 0xf1000442 ∧
    WordOk memsetBytes Common.Memset.code 6 0x210710 0x38001501 ∧
    WordOk memsetBytes Common.Memset.code 7 0x210714 0x54ffffc1 ∧
    WordOk memsetBytes Common.Memset.code 8 0x210718 0x1400000a ∧
    WordOk memsetBytes Common.Memset.code 9 0x21071c 0xb4000122 ∧
    WordOk memsetBytes Common.Memset.code 10 0x210720 0x12001c28 ∧
    WordOk memsetBytes Common.Memset.code 11 0x210724 0xb200c3e9 ∧
    WordOk memsetBytes Common.Memset.code 12 0x210728 0x9b097d08 ∧
    WordOk memsetBytes Common.Memset.code 13 0x21072c 0xaa1f03e9 ∧
    WordOk memsetBytes Common.Memset.code 14 0x210730 0xf8296808 ∧
    WordOk memsetBytes Common.Memset.code 15 0x210734 0x91002129 ∧
    WordOk memsetBytes Common.Memset.code 16 0x210738 0xeb02013f ∧
    WordOk memsetBytes Common.Memset.code 17 0x21073c 0x54ffffa3 ∧
    WordOk memsetBytes Common.Memset.code 18 0x210740 0xd65f03c0 :=
  ⟨memset_w0, memset_w1, memset_w2, memset_w3, memset_w4, memset_w5, memset_w6, memset_w7,
    memset_w8, memset_w9, memset_w10, memset_w11, memset_w12, memset_w13, memset_w14, memset_w15,
    memset_w16, memset_w17, memset_w18⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.memset_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.memset_words0
