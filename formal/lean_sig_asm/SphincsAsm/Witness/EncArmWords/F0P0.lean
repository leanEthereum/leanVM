module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 0 to 63 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w0 : WordOk verifyBytes Sphincs.SphincsVerify.code 0 0x210744 0xa9ba7bfd := by
  word_ok (apply Encodes.stp64 (some .Pre))

set_option maxRecDepth 100000 in
theorem verify_w1 : WordOk verifyBytes Sphincs.SphincsVerify.code 1 0x210748 0xa9016ffc := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w2 : WordOk verifyBytes Sphincs.SphincsVerify.code 2 0x21074c 0xa90267fa := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w3 : WordOk verifyBytes Sphincs.SphincsVerify.code 3 0x210750 0xa9035ff8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w4 : WordOk verifyBytes Sphincs.SphincsVerify.code 4 0x210754 0xa90457f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w5 : WordOk verifyBytes Sphincs.SphincsVerify.code 5 0x210758 0xa9054ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w6 : WordOk verifyBytes Sphincs.SphincsVerify.code 6 0x21075c 0x910003fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w7 : WordOk verifyBytes Sphincs.SphincsVerify.code 7 0x210760 0xd1401be9 := by
  word_ok (apply Encodes.sub_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w8 : WordOk verifyBytes Sphincs.SphincsVerify.code 8 0x210764 0xd14007ff := by
  word_ok (apply Encodes.sub_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w9 : WordOk verifyBytes Sphincs.SphincsVerify.code 9 0x210768 0xf94003ff := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w10 : WordOk verifyBytes Sphincs.SphincsVerify.code 10 0x21076c 0xeb2963ff := by
  word_ok (apply Encodes.subs_ext .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w11 : WordOk verifyBytes Sphincs.SphincsVerify.code 11 0x210770 0x54ffffa1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w12 : WordOk verifyBytes Sphincs.SphincsVerify.code 12 0x210774 0xd11143ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w13 : WordOk verifyBytes Sphincs.SphincsVerify.code 13 0x210778 0xf94003ff := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w14 : WordOk verifyBytes Sphincs.SphincsVerify.code 14 0x21077c 0xa9402408 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w15 : WordOk verifyBytes Sphincs.SphincsVerify.code 15 0x210780 0x7940200a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w16 : WordOk verifyBytes Sphincs.SphincsVerify.code 16 0x210784 0x914017f5 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w17 : WordOk verifyBytes Sphincs.SphincsVerify.code 17 0x210788 0x91400bfa := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w18 : WordOk verifyBytes Sphincs.SphincsVerify.code 18 0x21078c 0x91400bf8 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w19 : WordOk verifyBytes Sphincs.SphincsVerify.code 19 0x210790 0x914017f6 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w20 : WordOk verifyBytes Sphincs.SphincsVerify.code 20 0x210794 0xaa0203f4 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w21 : WordOk verifyBytes Sphincs.SphincsVerify.code 21 0x210798 0xa90323e1 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w22 : WordOk verifyBytes Sphincs.SphincsVerify.code 22 0x21079c 0xf8412008 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w23 : WordOk verifyBytes Sphincs.SphincsVerify.code 23 0x2107a0 0x912042b5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w24 : WordOk verifyBytes Sphincs.SphincsVerify.code 24 0x2107a4 0xf90023e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w25 : WordOk verifyBytes Sphincs.SphincsVerify.code 25 0x2107a8 0xf841a009 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w26 : WordOk verifyBytes Sphincs.SphincsVerify.code 26 0x2107ac 0x9124635a := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w27 : WordOk verifyBytes Sphincs.SphincsVerify.code 27 0x2107b0 0xf804a3e8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w28 : WordOk verifyBytes Sphincs.SphincsVerify.code 28 0x2107b4 0x79404408 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w29 : WordOk verifyBytes Sphincs.SphincsVerify.code 29 0x2107b8 0x911ca318 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w30 : WordOk verifyBytes Sphincs.SphincsVerify.code 30 0x2107bc 0xf80523e9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w31 : WordOk verifyBytes Sphincs.SphincsVerify.code 31 0x2107c0 0x910173f7 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w32 : WordOk verifyBytes Sphincs.SphincsVerify.code 32 0x2107c4 0x913482d6 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w33 : WordOk verifyBytes Sphincs.SphincsVerify.code 33 0x2107c8 0x7900b7e8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w34 : WordOk verifyBytes Sphincs.SphincsVerify.code 34 0x2107cc 0xa9402049 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w35 : WordOk verifyBytes Sphincs.SphincsVerify.code 35 0x2107d0 0x790093ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w36 : WordOk verifyBytes Sphincs.SphincsVerify.code 36 0x2107d4 0x5282b74a := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w37 : WordOk verifyBytes Sphincs.SphincsVerify.code 37 0x2107d8 0x9101b059 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w38 : WordOk verifyBytes Sphincs.SphincsVerify.code 38 0x2107dc 0x8b0a005b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w39 : WordOk verifyBytes Sphincs.SphincsVerify.code 39 0x2107e0 0x9282b4fc := by
  word_ok (apply Encodes.movn .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w40 : WordOk verifyBytes Sphincs.SphincsVerify.code 40 0x2107e4 0x5282b513 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w41 : WordOk verifyBytes Sphincs.SphincsVerify.code 41 0x2107e8 0xf91397e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w42 : WordOk verifyBytes Sphincs.SphincsVerify.code 42 0x2107ec 0x79402049 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w43 : WordOk verifyBytes Sphincs.SphincsVerify.code 43 0x2107f0 0xf9139be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w44 : WordOk verifyBytes Sphincs.SphincsVerify.code 44 0x2107f4 0x79002309 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w45 : WordOk verifyBytes Sphincs.SphincsVerify.code 45 0x2107f8 0xa97ba728 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w46 : WordOk verifyBytes Sphincs.SphincsVerify.code 46 0x2107fc 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w47 : WordOk verifyBytes Sphincs.SphincsVerify.code 47 0x210800 0x785c832a := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w48 : WordOk verifyBytes Sphincs.SphincsVerify.code 48 0x210804 0x910173e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w49 : WordOk verifyBytes Sphincs.SphincsVerify.code 49 0x210808 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w50 : WordOk verifyBytes Sphincs.SphincsVerify.code 50 0x21080c 0x52801682 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w51 : WordOk verifyBytes Sphincs.SphincsVerify.code 51 0x210810 0xf92e93e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w52 : WordOk verifyBytes Sphincs.SphincsVerify.code 52 0x210814 0xf85ca328 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w53 : WordOk verifyBytes Sphincs.SphincsVerify.code 53 0x210818 0xf92e97e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w54 : WordOk verifyBytes Sphincs.SphincsVerify.code 54 0x21081c 0xf85d2329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w55 : WordOk verifyBytes Sphincs.SphincsVerify.code 55 0x210820 0xf80122c8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w56 : WordOk verifyBytes Sphincs.SphincsVerify.code 56 0x210824 0x785da328 := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w57 : WordOk verifyBytes Sphincs.SphincsVerify.code 57 0x210828 0xf801a2c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w58 : WordOk verifyBytes Sphincs.SphincsVerify.code 58 0x21082c 0xf85dc329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w59 : WordOk verifyBytes Sphincs.SphincsVerify.code 59 0x210830 0x780222c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w60 : WordOk verifyBytes Sphincs.SphincsVerify.code 60 0x210834 0xf85e4328 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w61 : WordOk verifyBytes Sphincs.SphincsVerify.code 61 0x210838 0xf80242c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w62 : WordOk verifyBytes Sphincs.SphincsVerify.code 62 0x21083c 0x785ec329 := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w63 : WordOk verifyBytes Sphincs.SphincsVerify.code 63 0x210840 0xf802c2c8 := by
  word_ok (apply Encodes.stur64)

/-- Words 0 to 63. -/
theorem verify_words0 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 0 0x210744 0xa9ba7bfd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1 0x210748 0xa9016ffc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 2 0x21074c 0xa90267fa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 3 0x210750 0xa9035ff8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 4 0x210754 0xa90457f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 5 0x210758 0xa9054ff4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 6 0x21075c 0x910003fd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 7 0x210760 0xd1401be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 8 0x210764 0xd14007ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 9 0x210768 0xf94003ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 10 0x21076c 0xeb2963ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 11 0x210770 0x54ffffa1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 12 0x210774 0xd11143ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 13 0x210778 0xf94003ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 14 0x21077c 0xa9402408 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 15 0x210780 0x7940200a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 16 0x210784 0x914017f5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 17 0x210788 0x91400bfa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 18 0x21078c 0x91400bf8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 19 0x210790 0x914017f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 20 0x210794 0xaa0203f4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 21 0x210798 0xa90323e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 22 0x21079c 0xf8412008 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 23 0x2107a0 0x912042b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 24 0x2107a4 0xf90023e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 25 0x2107a8 0xf841a009 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 26 0x2107ac 0x9124635a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 27 0x2107b0 0xf804a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 28 0x2107b4 0x79404408 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 29 0x2107b8 0x911ca318 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 30 0x2107bc 0xf80523e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 31 0x2107c0 0x910173f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 32 0x2107c4 0x913482d6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 33 0x2107c8 0x7900b7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 34 0x2107cc 0xa9402049 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 35 0x2107d0 0x790093ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 36 0x2107d4 0x5282b74a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 37 0x2107d8 0x9101b059 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 38 0x2107dc 0x8b0a005b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 39 0x2107e0 0x9282b4fc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 40 0x2107e4 0x5282b513 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 41 0x2107e8 0xf91397e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 42 0x2107ec 0x79402049 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 43 0x2107f0 0xf9139be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 44 0x2107f4 0x79002309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 45 0x2107f8 0xa97ba728 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 46 0x2107fc 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 47 0x210800 0x785c832a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 48 0x210804 0x910173e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 49 0x210808 0x91348021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 50 0x21080c 0x52801682 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 51 0x210810 0xf92e93e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 52 0x210814 0xf85ca328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 53 0x210818 0xf92e97e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 54 0x21081c 0xf85d2329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 55 0x210820 0xf80122c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 56 0x210824 0x785da328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 57 0x210828 0xf801a2c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 58 0x21082c 0xf85dc329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 59 0x210830 0x780222c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 60 0x210834 0xf85e4328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 61 0x210838 0xf80242c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 62 0x21083c 0x785ec329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 63 0x210840 0xf802c2c8 :=
  ⟨verify_w0, verify_w1, verify_w2, verify_w3, verify_w4, verify_w5, verify_w6, verify_w7,
    verify_w8, verify_w9, verify_w10, verify_w11, verify_w12, verify_w13, verify_w14, verify_w15,
    verify_w16, verify_w17, verify_w18, verify_w19, verify_w20, verify_w21, verify_w22, verify_w23,
    verify_w24, verify_w25, verify_w26, verify_w27, verify_w28, verify_w29, verify_w30, verify_w31,
    verify_w32, verify_w33, verify_w34, verify_w35, verify_w36, verify_w37, verify_w38, verify_w39,
    verify_w40, verify_w41, verify_w42, verify_w43, verify_w44, verify_w45, verify_w46, verify_w47,
    verify_w48, verify_w49, verify_w50, verify_w51, verify_w52, verify_w53, verify_w54, verify_w55,
    verify_w56, verify_w57, verify_w58, verify_w59, verify_w60, verify_w61, verify_w62, verify_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words0
