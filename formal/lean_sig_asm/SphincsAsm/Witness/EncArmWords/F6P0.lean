module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F6Bytes

/-!
# Words 0 to 58 of `Common.Hash.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem hash_w0 : WordOk hashBytes Common.Hash.code 0 0x2132f0 0xd10643ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w1 : WordOk hashBytes Common.Hash.code 1 0x2132f4 0xa9157bfd := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w2 : WordOk hashBytes Common.Hash.code 2 0x2132f8 0xf900b3fc := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem hash_w3 : WordOk hashBytes Common.Hash.code 3 0x2132fc 0xa91757f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w4 : WordOk hashBytes Common.Hash.code 4 0x213300 0xa9184ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w5 : WordOk hashBytes Common.Hash.code 5 0x213304 0x910543fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w6 : WordOk hashBytes Common.Hash.code 6 0x213308 0xaa0203f4 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w7 : WordOk hashBytes Common.Hash.code 7 0x21330c 0x52801108 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem hash_w8 : WordOk hashBytes Common.Hash.code 8 0x213310 0xd10223b6 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w9 : WordOk hashBytes Common.Hash.code 9 0x213314 0xaa0103f5 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w10 : WordOk hashBytes Common.Hash.code 10 0x213318 0xaa0003f3 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w11 : WordOk hashBytes Common.Hash.code 11 0x21331c 0xcb020102 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w12 : WordOk hashBytes Common.Hash.code 12 0x213320 0x8b1402c0 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w13 : WordOk hashBytes Common.Hash.code 13 0x213324 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w14 : WordOk hashBytes Common.Hash.code 14 0x213328 0xa90bffff := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w15 : WordOk hashBytes Common.Hash.code 15 0x21332c 0xa90affff := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w16 : WordOk hashBytes Common.Hash.code 16 0x213330 0xa909ffff := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w17 : WordOk hashBytes Common.Hash.code 17 0x213334 0xa908ffff := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w18 : WordOk hashBytes Common.Hash.code 18 0x213338 0x97fff4f0 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem hash_w19 : WordOk hashBytes Common.Hash.code 19 0x21333c 0xd10223a0 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w20 : WordOk hashBytes Common.Hash.code 20 0x213340 0xaa1503e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w21 : WordOk hashBytes Common.Hash.code 21 0x213344 0xaa1403e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem hash_w22 : WordOk hashBytes Common.Hash.code 22 0x213348 0x97fff4d9 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem hash_w23 : WordOk hashBytes Common.Hash.code 23 0x21334c 0x38746ac8 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem hash_w24 : WordOk hashBytes Common.Hash.code 24 0x213350 0x385ff3a9 := by
  word_ok (apply Encodes.ldurb)

set_option maxRecDepth 100000 in
theorem hash_w25 : WordOk hashBytes Common.Hash.code 25 0x213354 0x910003e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w26 : WordOk hashBytes Common.Hash.code 26 0x213358 0x52000108 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem hash_w27 : WordOk hashBytes Common.Hash.code 27 0x21335c 0x38346ac8 := by
  word_ok (apply Encodes.strb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem hash_w28 : WordOk hashBytes Common.Hash.code 28 0x213360 0x52190129 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem hash_w29 : WordOk hashBytes Common.Hash.code 29 0x213364 0xa977a3aa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w30 : WordOk hashBytes Common.Hash.code 30 0x213368 0x381ff3a9 := by
  word_ok (apply Encodes.sturb)

set_option maxRecDepth 100000 in
theorem hash_w31 : WordOk hashBytes Common.Hash.code 31 0x21336c 0xa90023ea := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w32 : WordOk hashBytes Common.Hash.code 32 0x213370 0xa978aba9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w33 : WordOk hashBytes Common.Hash.code 33 0x213374 0xa9012be9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w34 : WordOk hashBytes Common.Hash.code 34 0x213378 0xa979a7a8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w35 : WordOk hashBytes Common.Hash.code 35 0x21337c 0xa90227e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w36 : WordOk hashBytes Common.Hash.code 36 0x213380 0xa97aaba8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w37 : WordOk hashBytes Common.Hash.code 37 0x213384 0xa9032be8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w38 : WordOk hashBytes Common.Hash.code 38 0x213388 0xa97ba7a8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w39 : WordOk hashBytes Common.Hash.code 39 0x21338c 0xa90427e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w40 : WordOk hashBytes Common.Hash.code 40 0x213390 0xa97caba8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w41 : WordOk hashBytes Common.Hash.code 41 0x213394 0xa9052be8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w42 : WordOk hashBytes Common.Hash.code 42 0x213398 0xa97da7a8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w43 : WordOk hashBytes Common.Hash.code 43 0x21339c 0xa90627e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w44 : WordOk hashBytes Common.Hash.code 44 0x2133a0 0xa97eaba8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w45 : WordOk hashBytes Common.Hash.code 45 0x2133a4 0xf85f83a9 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem hash_w46 : WordOk hashBytes Common.Hash.code 46 0x2133a8 0xa9072be8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w47 : WordOk hashBytes Common.Hash.code 47 0x2133ac 0xf90043e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem hash_w48 : WordOk hashBytes Common.Hash.code 48 0x2133b0 0x97fffeec := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem hash_w49 : WordOk hashBytes Common.Hash.code 49 0x2133b4 0xa94027e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w50 : WordOk hashBytes Common.Hash.code 50 0x2133b8 0xa9002668 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w51 : WordOk hashBytes Common.Hash.code 51 0x2133bc 0xa9412be8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w52 : WordOk hashBytes Common.Hash.code 52 0x2133c0 0xa9012a68 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem hash_w53 : WordOk hashBytes Common.Hash.code 53 0x2133c4 0xa9584ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w54 : WordOk hashBytes Common.Hash.code 54 0x2133c8 0xf940b3fc := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem hash_w55 : WordOk hashBytes Common.Hash.code 55 0x2133cc 0xa95757f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w56 : WordOk hashBytes Common.Hash.code 56 0x2133d0 0xa9557bfd := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem hash_w57 : WordOk hashBytes Common.Hash.code 57 0x2133d4 0x910643ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem hash_w58 : WordOk hashBytes Common.Hash.code 58 0x2133d8 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 0 to 58. -/
theorem hash_words0 :
    WordOk hashBytes Common.Hash.code 0 0x2132f0 0xd10643ff ∧
    WordOk hashBytes Common.Hash.code 1 0x2132f4 0xa9157bfd ∧
    WordOk hashBytes Common.Hash.code 2 0x2132f8 0xf900b3fc ∧
    WordOk hashBytes Common.Hash.code 3 0x2132fc 0xa91757f6 ∧
    WordOk hashBytes Common.Hash.code 4 0x213300 0xa9184ff4 ∧
    WordOk hashBytes Common.Hash.code 5 0x213304 0x910543fd ∧
    WordOk hashBytes Common.Hash.code 6 0x213308 0xaa0203f4 ∧
    WordOk hashBytes Common.Hash.code 7 0x21330c 0x52801108 ∧
    WordOk hashBytes Common.Hash.code 8 0x213310 0xd10223b6 ∧
    WordOk hashBytes Common.Hash.code 9 0x213314 0xaa0103f5 ∧
    WordOk hashBytes Common.Hash.code 10 0x213318 0xaa0003f3 ∧
    WordOk hashBytes Common.Hash.code 11 0x21331c 0xcb020102 ∧
    WordOk hashBytes Common.Hash.code 12 0x213320 0x8b1402c0 ∧
    WordOk hashBytes Common.Hash.code 13 0x213324 0x2a1f03e1 ∧
    WordOk hashBytes Common.Hash.code 14 0x213328 0xa90bffff ∧
    WordOk hashBytes Common.Hash.code 15 0x21332c 0xa90affff ∧
    WordOk hashBytes Common.Hash.code 16 0x213330 0xa909ffff ∧
    WordOk hashBytes Common.Hash.code 17 0x213334 0xa908ffff ∧
    WordOk hashBytes Common.Hash.code 18 0x213338 0x97fff4f0 ∧
    WordOk hashBytes Common.Hash.code 19 0x21333c 0xd10223a0 ∧
    WordOk hashBytes Common.Hash.code 20 0x213340 0xaa1503e1 ∧
    WordOk hashBytes Common.Hash.code 21 0x213344 0xaa1403e2 ∧
    WordOk hashBytes Common.Hash.code 22 0x213348 0x97fff4d9 ∧
    WordOk hashBytes Common.Hash.code 23 0x21334c 0x38746ac8 ∧
    WordOk hashBytes Common.Hash.code 24 0x213350 0x385ff3a9 ∧
    WordOk hashBytes Common.Hash.code 25 0x213354 0x910003e0 ∧
    WordOk hashBytes Common.Hash.code 26 0x213358 0x52000108 ∧
    WordOk hashBytes Common.Hash.code 27 0x21335c 0x38346ac8 ∧
    WordOk hashBytes Common.Hash.code 28 0x213360 0x52190129 ∧
    WordOk hashBytes Common.Hash.code 29 0x213364 0xa977a3aa ∧
    WordOk hashBytes Common.Hash.code 30 0x213368 0x381ff3a9 ∧
    WordOk hashBytes Common.Hash.code 31 0x21336c 0xa90023ea ∧
    WordOk hashBytes Common.Hash.code 32 0x213370 0xa978aba9 ∧
    WordOk hashBytes Common.Hash.code 33 0x213374 0xa9012be9 ∧
    WordOk hashBytes Common.Hash.code 34 0x213378 0xa979a7a8 ∧
    WordOk hashBytes Common.Hash.code 35 0x21337c 0xa90227e8 ∧
    WordOk hashBytes Common.Hash.code 36 0x213380 0xa97aaba8 ∧
    WordOk hashBytes Common.Hash.code 37 0x213384 0xa9032be8 ∧
    WordOk hashBytes Common.Hash.code 38 0x213388 0xa97ba7a8 ∧
    WordOk hashBytes Common.Hash.code 39 0x21338c 0xa90427e8 ∧
    WordOk hashBytes Common.Hash.code 40 0x213390 0xa97caba8 ∧
    WordOk hashBytes Common.Hash.code 41 0x213394 0xa9052be8 ∧
    WordOk hashBytes Common.Hash.code 42 0x213398 0xa97da7a8 ∧
    WordOk hashBytes Common.Hash.code 43 0x21339c 0xa90627e8 ∧
    WordOk hashBytes Common.Hash.code 44 0x2133a0 0xa97eaba8 ∧
    WordOk hashBytes Common.Hash.code 45 0x2133a4 0xf85f83a9 ∧
    WordOk hashBytes Common.Hash.code 46 0x2133a8 0xa9072be8 ∧
    WordOk hashBytes Common.Hash.code 47 0x2133ac 0xf90043e9 ∧
    WordOk hashBytes Common.Hash.code 48 0x2133b0 0x97fffeec ∧
    WordOk hashBytes Common.Hash.code 49 0x2133b4 0xa94027e8 ∧
    WordOk hashBytes Common.Hash.code 50 0x2133b8 0xa9002668 ∧
    WordOk hashBytes Common.Hash.code 51 0x2133bc 0xa9412be8 ∧
    WordOk hashBytes Common.Hash.code 52 0x2133c0 0xa9012a68 ∧
    WordOk hashBytes Common.Hash.code 53 0x2133c4 0xa9584ff4 ∧
    WordOk hashBytes Common.Hash.code 54 0x2133c8 0xf940b3fc ∧
    WordOk hashBytes Common.Hash.code 55 0x2133cc 0xa95757f6 ∧
    WordOk hashBytes Common.Hash.code 56 0x2133d0 0xa9557bfd ∧
    WordOk hashBytes Common.Hash.code 57 0x2133d4 0x910643ff ∧
    WordOk hashBytes Common.Hash.code 58 0x2133d8 0xd65f03c0 :=
  ⟨hash_w0, hash_w1, hash_w2, hash_w3, hash_w4, hash_w5, hash_w6, hash_w7, hash_w8, hash_w9,
    hash_w10, hash_w11, hash_w12, hash_w13, hash_w14, hash_w15, hash_w16, hash_w17, hash_w18,
    hash_w19, hash_w20, hash_w21, hash_w22, hash_w23, hash_w24, hash_w25, hash_w26, hash_w27,
    hash_w28, hash_w29, hash_w30, hash_w31, hash_w32, hash_w33, hash_w34, hash_w35, hash_w36,
    hash_w37, hash_w38, hash_w39, hash_w40, hash_w41, hash_w42, hash_w43, hash_w44, hash_w45,
    hash_w46, hash_w47, hash_w48, hash_w49, hash_w50, hash_w51, hash_w52, hash_w53, hash_w54,
    hash_w55, hash_w56, hash_w57, hash_w58⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.hash_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.hash_words0
