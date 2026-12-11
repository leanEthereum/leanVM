module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 64 to 127 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w64 : WordOk verifyBytes Sphincs.SphincsVerify.code 64 0x210844 0x785fe328 := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w65 : WordOk verifyBytes Sphincs.SphincsVerify.code 65 0x210848 0x780342c9 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w66 : WordOk verifyBytes Sphincs.SphincsVerify.code 66 0x21084c 0xf85f6329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w67 : WordOk verifyBytes Sphincs.SphincsVerify.code 67 0x210850 0x780462c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w68 : WordOk verifyBytes Sphincs.SphincsVerify.code 68 0x210854 0xf85ee328 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w69 : WordOk verifyBytes Sphincs.SphincsVerify.code 69 0x210858 0xf803e2c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w70 : WordOk verifyBytes Sphincs.SphincsVerify.code 70 0x21085c 0x79402329 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w71 : WordOk verifyBytes Sphincs.SphincsVerify.code 71 0x210860 0xf80362c8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w72 : WordOk verifyBytes Sphincs.SphincsVerify.code 72 0x210864 0x780582c9 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w73 : WordOk verifyBytes Sphincs.SphincsVerify.code 73 0x210868 0xa9402329 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w74 : WordOk verifyBytes Sphincs.SphincsVerify.code 74 0x21086c 0x790a42aa := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w75 : WordOk verifyBytes Sphincs.SphincsVerify.code 75 0x210870 0xf841232a := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w76 : WordOk verifyBytes Sphincs.SphincsVerify.code 76 0x210874 0xa904a2c9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w77 : WordOk verifyBytes Sphincs.SphincsVerify.code 77 0x210878 0x79404729 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w78 : WordOk verifyBytes Sphincs.SphincsVerify.code 78 0x21087c 0xf841a328 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w79 : WordOk verifyBytes Sphincs.SphincsVerify.code 79 0x210880 0xf805a2ca := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w80 : WordOk verifyBytes Sphincs.SphincsVerify.code 80 0x210884 0xf842432a := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w81 : WordOk verifyBytes Sphincs.SphincsVerify.code 81 0x210888 0x7806a2c9 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w82 : WordOk verifyBytes Sphincs.SphincsVerify.code 82 0x21088c 0xf842c329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w83 : WordOk verifyBytes Sphincs.SphincsVerify.code 83 0x210890 0xf80622c8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w84 : WordOk verifyBytes Sphincs.SphincsVerify.code 84 0x210894 0x79406b28 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w85 : WordOk verifyBytes Sphincs.SphincsVerify.code 85 0x210898 0xf80742c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w86 : WordOk verifyBytes Sphincs.SphincsVerify.code 86 0x21089c 0xf843e329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w87 : WordOk verifyBytes Sphincs.SphincsVerify.code 87 0x2108a0 0xf806c2ca := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w88 : WordOk verifyBytes Sphincs.SphincsVerify.code 88 0x2108a4 0xf843632a := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w89 : WordOk verifyBytes Sphincs.SphincsVerify.code 89 0x2108a8 0x7807c2c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w90 : WordOk verifyBytes Sphincs.SphincsVerify.code 90 0x2108ac 0x79408f28 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w91 : WordOk verifyBytes Sphincs.SphincsVerify.code 91 0x2108b0 0xf80862c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w92 : WordOk verifyBytes Sphincs.SphincsVerify.code 92 0x2108b4 0xf807e2ca := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w93 : WordOk verifyBytes Sphincs.SphincsVerify.code 93 0x2108b8 0xa944a72a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w94 : WordOk verifyBytes Sphincs.SphincsVerify.code 94 0x2108bc 0x7808e2c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w95 : WordOk verifyBytes Sphincs.SphincsVerify.code 95 0x2108c0 0x7940b328 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w96 : WordOk verifyBytes Sphincs.SphincsVerify.code 96 0x2108c4 0x780a02c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w97 : WordOk verifyBytes Sphincs.SphincsVerify.code 97 0x2108c8 0x7940d728 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w98 : WordOk verifyBytes Sphincs.SphincsVerify.code 98 0x2108cc 0xa90926ca := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w99 : WordOk verifyBytes Sphincs.SphincsVerify.code 99 0x2108d0 0xf8462329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w100 : WordOk verifyBytes Sphincs.SphincsVerify.code 100 0x2108d4 0xf845a32a := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w101 : WordOk verifyBytes Sphincs.SphincsVerify.code 101 0x2108d8 0x780b22c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w102 : WordOk verifyBytes Sphincs.SphincsVerify.code 102 0x2108dc 0xf80aa2c9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w103 : WordOk verifyBytes Sphincs.SphincsVerify.code 103 0x2108e0 0xf80a22ca := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w104 : WordOk verifyBytes Sphincs.SphincsVerify.code 104 0x2108e4 0x97ffff72 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w105 : WordOk verifyBytes Sphincs.SphincsVerify.code 105 0x2108e8 0xf85a6328 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w106 : WordOk verifyBytes Sphincs.SphincsVerify.code 106 0x2108ec 0xf85ae329 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w107 : WordOk verifyBytes Sphincs.SphincsVerify.code 107 0x2108f0 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w108 : WordOk verifyBytes Sphincs.SphincsVerify.code 108 0x2108f4 0x785b632a := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w109 : WordOk verifyBytes Sphincs.SphincsVerify.code 109 0x2108f8 0x91348000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w110 : WordOk verifyBytes Sphincs.SphincsVerify.code 110 0x2108fc 0x910173e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w111 : WordOk verifyBytes Sphincs.SphincsVerify.code 111 0x210900 0x528018c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w112 : WordOk verifyBytes Sphincs.SphincsVerify.code 112 0x210904 0xf80b42e8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w113 : WordOk verifyBytes Sphincs.SphincsVerify.code 113 0x210908 0xf80bc2e9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w114 : WordOk verifyBytes Sphincs.SphincsVerify.code 114 0x21090c 0x780c42ea := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w115 : WordOk verifyBytes Sphincs.SphincsVerify.code 115 0x210910 0x97ffff67 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w116 : WordOk verifyBytes Sphincs.SphincsVerify.code 116 0x210914 0x8b1c0348 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w117 : WordOk verifyBytes Sphincs.SphincsVerify.code 117 0x210918 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w118 : WordOk verifyBytes Sphincs.SphincsVerify.code 118 0x21091c 0x528018c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w119 : WordOk verifyBytes Sphincs.SphincsVerify.code 119 0x210920 0x8b130100 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w120 : WordOk verifyBytes Sphincs.SphincsVerify.code 120 0x210924 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w121 : WordOk verifyBytes Sphincs.SphincsVerify.code 121 0x210928 0x97ffff61 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w122 : WordOk verifyBytes Sphincs.SphincsVerify.code 122 0x21092c 0xb1031b9c := by
  word_ok (apply Encodes.adds_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w123 : WordOk verifyBytes Sphincs.SphincsVerify.code 123 0x210930 0x91031b39 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w124 : WordOk verifyBytes Sphincs.SphincsVerify.code 124 0x210934 0x54fff621 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w125 : WordOk verifyBytes Sphincs.SphincsVerify.code 125 0x210938 0x91400bf6 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w126 : WordOk verifyBytes Sphincs.SphincsVerify.code 126 0x21093c 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w127 : WordOk verifyBytes Sphincs.SphincsVerify.code 127 0x210940 0x52802882 := by
  word_ok (apply Encodes.movz .LSL0)

/-- Words 64 to 127. -/
theorem verify_words1 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 64 0x210844 0x785fe328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 65 0x210848 0x780342c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 66 0x21084c 0xf85f6329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 67 0x210850 0x780462c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 68 0x210854 0xf85ee328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 69 0x210858 0xf803e2c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 70 0x21085c 0x79402329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 71 0x210860 0xf80362c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 72 0x210864 0x780582c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 73 0x210868 0xa9402329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 74 0x21086c 0x790a42aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 75 0x210870 0xf841232a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 76 0x210874 0xa904a2c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 77 0x210878 0x79404729 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 78 0x21087c 0xf841a328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 79 0x210880 0xf805a2ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 80 0x210884 0xf842432a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 81 0x210888 0x7806a2c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 82 0x21088c 0xf842c329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 83 0x210890 0xf80622c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 84 0x210894 0x79406b28 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 85 0x210898 0xf80742c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 86 0x21089c 0xf843e329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 87 0x2108a0 0xf806c2ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 88 0x2108a4 0xf843632a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 89 0x2108a8 0x7807c2c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 90 0x2108ac 0x79408f28 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 91 0x2108b0 0xf80862c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 92 0x2108b4 0xf807e2ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 93 0x2108b8 0xa944a72a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 94 0x2108bc 0x7808e2c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 95 0x2108c0 0x7940b328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 96 0x2108c4 0x780a02c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 97 0x2108c8 0x7940d728 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 98 0x2108cc 0xa90926ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 99 0x2108d0 0xf8462329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 100 0x2108d4 0xf845a32a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 101 0x2108d8 0x780b22c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 102 0x2108dc 0xf80aa2c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 103 0x2108e0 0xf80a22ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 104 0x2108e4 0x97ffff72 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 105 0x2108e8 0xf85a6328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 106 0x2108ec 0xf85ae329 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 107 0x2108f0 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 108 0x2108f4 0x785b632a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 109 0x2108f8 0x91348000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 110 0x2108fc 0x910173e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 111 0x210900 0x528018c2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 112 0x210904 0xf80b42e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 113 0x210908 0xf80bc2e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 114 0x21090c 0x780c42ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 115 0x210910 0x97ffff67 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 116 0x210914 0x8b1c0348 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 117 0x210918 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 118 0x21091c 0x528018c2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 119 0x210920 0x8b130100 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 120 0x210924 0x91348021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 121 0x210928 0x97ffff61 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 122 0x21092c 0xb1031b9c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 123 0x210930 0x91031b39 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 124 0x210934 0x54fff621 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 125 0x210938 0x91400bf6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 126 0x21093c 0x2a1f03e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 127 0x210940 0x52802882 :=
  ⟨verify_w64, verify_w65, verify_w66, verify_w67, verify_w68, verify_w69, verify_w70, verify_w71,
    verify_w72, verify_w73, verify_w74, verify_w75, verify_w76, verify_w77, verify_w78, verify_w79,
    verify_w80, verify_w81, verify_w82, verify_w83, verify_w84, verify_w85, verify_w86, verify_w87,
    verify_w88, verify_w89, verify_w90, verify_w91, verify_w92, verify_w93, verify_w94, verify_w95,
    verify_w96, verify_w97, verify_w98, verify_w99, verify_w100, verify_w101, verify_w102,
    verify_w103, verify_w104, verify_w105, verify_w106, verify_w107, verify_w108, verify_w109,
    verify_w110, verify_w111, verify_w112, verify_w113, verify_w114, verify_w115, verify_w116,
    verify_w117, verify_w118, verify_w119, verify_w120, verify_w121, verify_w122, verify_w123,
    verify_w124, verify_w125, verify_w126, verify_w127⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words1
