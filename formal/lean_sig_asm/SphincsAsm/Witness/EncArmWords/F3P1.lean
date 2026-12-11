module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F3Bytes

/-!
# Words 64 to 127 of `Common.KeccakF.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem keccakF_w64 : WordOk keccakFBytes Common.KeccakF.code 64 0x213060 0x93caad41 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w65 : WordOk keccakFBytes Common.KeccakF.code 65 0x213064 0xf94017ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w66 : WordOk keccakFBytes Common.KeccakF.code 66 0x213068 0xf90037f1 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w67 : WordOk keccakFBytes Common.KeccakF.code 67 0x21306c 0xca0f036b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w68 : WordOk keccakFBytes Common.KeccakF.code 68 0x213070 0x93c95531 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w69 : WordOk keccakFBytes Common.KeccakF.code 69 0x213074 0xca050108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w70 : WordOk keccakFBytes Common.KeccakF.code 70 0x213078 0xca0f00c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w71 : WordOk keccakFBytes Common.KeccakF.code 71 0x21307c 0xf9402fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w72 : WordOk keccakFBytes Common.KeccakF.code 72 0x213080 0xaa1203fc := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w73 : WordOk keccakFBytes Common.KeccakF.code 73 0x213084 0x93cbc972 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w74 : WordOk keccakFBytes Common.KeccakF.code 74 0x213088 0xca02014b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w75 : WordOk keccakFBytes Common.KeccakF.code 75 0x21308c 0x93c89106 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w76 : WordOk keccakFBytes Common.KeccakF.code 76 0x213090 0x93c9b12a := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w77 : WordOk keccakFBytes Common.KeccakF.code 77 0x213094 0xca1e0268 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w78 : WordOk keccakFBytes Common.KeccakF.code 78 0x213098 0xca030209 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w79 : WordOk keccakFBytes Common.KeccakF.code 79 0x21309c 0xca1e01b0 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w80 : WordOk keccakFBytes Common.KeccakF.code 80 0x2130a0 0x93c84d0d := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w81 : WordOk keccakFBytes Common.KeccakF.code 81 0x2130a4 0x93c90d2e := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w82 : WordOk keccakFBytes Common.KeccakF.code 82 0x2130a8 0xca0500e9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w83 : WordOk keccakFBytes Common.KeccakF.code 83 0x2130ac 0x93d0fe13 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w84 : WordOk keccakFBytes Common.KeccakF.code 84 0x2130b0 0xca0f0280 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w85 : WordOk keccakFBytes Common.KeccakF.code 85 0x2130b4 0x93c99d30 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w86 : WordOk keccakFBytes Common.KeccakF.code 86 0x2130b8 0xa94427e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w87 : WordOk keccakFBytes Common.KeccakF.code 87 0x2130bc 0xca030108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w88 : WordOk keccakFBytes Common.KeccakF.code 88 0x2130c0 0xf9400be7 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w89 : WordOk keccakFBytes Common.KeccakF.code 89 0x2130c4 0x93c8e919 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w90 : WordOk keccakFBytes Common.KeccakF.code 90 0x2130c8 0x93c0e014 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w91 : WordOk keccakFBytes Common.KeccakF.code 91 0x2130cc 0xca0202e8 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w92 : WordOk keccakFBytes Common.KeccakF.code 92 0x2130d0 0xca0f02c0 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w93 : WordOk keccakFBytes Common.KeccakF.code 93 0x2130d4 0xca020136 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w94 : WordOk keccakFBytes Common.KeccakF.code 94 0x2130d8 0x93c8b909 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w95 : WordOk keccakFBytes Common.KeccakF.code 95 0x2130dc 0x93c09408 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w96 : WordOk keccakFBytes Common.KeccakF.code 96 0x2130e0 0x93d672c0 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w97 : WordOk keccakFBytes Common.KeccakF.code 97 0x2130e4 0xca1e0316 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w98 : WordOk keccakFBytes Common.KeccakF.code 98 0x2130e8 0xca0500f8 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w99 : WordOk keccakFBytes Common.KeccakF.code 99 0x2130ec 0xf9402be7 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w100 : WordOk keccakFBytes Common.KeccakF.code 100 0x2130f0 0xca030357 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w101 : WordOk keccakFBytes Common.KeccakF.code 101 0x2130f4 0xca0502a5 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w102 : WordOk keccakFBytes Common.KeccakF.code 102 0x2130f8 0x93d6dada := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w103 : WordOk keccakFBytes Common.KeccakF.code 103 0x2130fc 0xca0300e3 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w104 : WordOk keccakFBytes Common.KeccakF.code 104 0x213100 0xf9400fe7 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w105 : WordOk keccakFBytes Common.KeccakF.code 105 0x213104 0x93d7c6f6 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w106 : WordOk keccakFBytes Common.KeccakF.code 106 0x213108 0x93d82317 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w107 : WordOk keccakFBytes Common.KeccakF.code 107 0x21310c 0x93c30878 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w108 : WordOk keccakFBytes Common.KeccakF.code 108 0x213110 0x93c524bb := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w109 : WordOk keccakFBytes Common.KeccakF.code 109 0x213114 0xca0f00ef := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w110 : WordOk keccakFBytes Common.KeccakF.code 110 0x213118 0x8a310025 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w111 : WordOk keccakFBytes Common.KeccakF.code 111 0x21311c 0xca020382 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w112 : WordOk keccakFBytes Common.KeccakF.code 112 0x213120 0x93cf65f5 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w113 : WordOk keccakFBytes Common.KeccakF.code 113 0x213124 0xf94013ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w114 : WordOk keccakFBytes Common.KeccakF.code 114 0x213128 0xca0400a7 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w115 : WordOk keccakFBytes Common.KeccakF.code 115 0x21312c 0xb0ffff65 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem keccakF_w116 : WordOk keccakFBytes Common.KeccakF.code 116 0x213130 0x910920a5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem keccakF_w117 : WordOk keccakFBytes Common.KeccakF.code 117 0x213134 0x93cbf56b := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w118 : WordOk keccakFBytes Common.KeccakF.code 118 0x213138 0xca1e01e3 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w119 : WordOk keccakFBytes Common.KeccakF.code 119 0x21313c 0xf94037ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w120 : WordOk keccakFBytes Common.KeccakF.code 120 0x213140 0x93c25c5c := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w121 : WordOk keccakFBytes Common.KeccakF.code 121 0x213144 0x93c3f87e := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w122 : WordOk keccakFBytes Common.KeccakF.code 122 0x213148 0x8a210242 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w123 : WordOk keccakFBytes Common.KeccakF.code 123 0x21314c 0x8a320183 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w124 : WordOk keccakFBytes Common.KeccakF.code 124 0x213150 0xf86f68a5 := by
  word_ok (apply Encodes.ldr64_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem keccakF_w125 : WordOk keccakFBytes Common.KeccakF.code 125 0x213154 0xca110042 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w126 : WordOk keccakFBytes Common.KeccakF.code 126 0x213158 0xca010063 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w127 : WordOk keccakFBytes Common.KeccakF.code 127 0x21315c 0x8a2c0081 := by
  word_ok (apply Encodes.bic_s .LSL)

/-- Words 64 to 127. -/
theorem keccakF_words1 :
    WordOk keccakFBytes Common.KeccakF.code 64 0x213060 0x93caad41 ∧
    WordOk keccakFBytes Common.KeccakF.code 65 0x213064 0xf94017ea ∧
    WordOk keccakFBytes Common.KeccakF.code 66 0x213068 0xf90037f1 ∧
    WordOk keccakFBytes Common.KeccakF.code 67 0x21306c 0xca0f036b ∧
    WordOk keccakFBytes Common.KeccakF.code 68 0x213070 0x93c95531 ∧
    WordOk keccakFBytes Common.KeccakF.code 69 0x213074 0xca050108 ∧
    WordOk keccakFBytes Common.KeccakF.code 70 0x213078 0xca0f00c9 ∧
    WordOk keccakFBytes Common.KeccakF.code 71 0x21307c 0xf9402fed ∧
    WordOk keccakFBytes Common.KeccakF.code 72 0x213080 0xaa1203fc ∧
    WordOk keccakFBytes Common.KeccakF.code 73 0x213084 0x93cbc972 ∧
    WordOk keccakFBytes Common.KeccakF.code 74 0x213088 0xca02014b ∧
    WordOk keccakFBytes Common.KeccakF.code 75 0x21308c 0x93c89106 ∧
    WordOk keccakFBytes Common.KeccakF.code 76 0x213090 0x93c9b12a ∧
    WordOk keccakFBytes Common.KeccakF.code 77 0x213094 0xca1e0268 ∧
    WordOk keccakFBytes Common.KeccakF.code 78 0x213098 0xca030209 ∧
    WordOk keccakFBytes Common.KeccakF.code 79 0x21309c 0xca1e01b0 ∧
    WordOk keccakFBytes Common.KeccakF.code 80 0x2130a0 0x93c84d0d ∧
    WordOk keccakFBytes Common.KeccakF.code 81 0x2130a4 0x93c90d2e ∧
    WordOk keccakFBytes Common.KeccakF.code 82 0x2130a8 0xca0500e9 ∧
    WordOk keccakFBytes Common.KeccakF.code 83 0x2130ac 0x93d0fe13 ∧
    WordOk keccakFBytes Common.KeccakF.code 84 0x2130b0 0xca0f0280 ∧
    WordOk keccakFBytes Common.KeccakF.code 85 0x2130b4 0x93c99d30 ∧
    WordOk keccakFBytes Common.KeccakF.code 86 0x2130b8 0xa94427e8 ∧
    WordOk keccakFBytes Common.KeccakF.code 87 0x2130bc 0xca030108 ∧
    WordOk keccakFBytes Common.KeccakF.code 88 0x2130c0 0xf9400be7 ∧
    WordOk keccakFBytes Common.KeccakF.code 89 0x2130c4 0x93c8e919 ∧
    WordOk keccakFBytes Common.KeccakF.code 90 0x2130c8 0x93c0e014 ∧
    WordOk keccakFBytes Common.KeccakF.code 91 0x2130cc 0xca0202e8 ∧
    WordOk keccakFBytes Common.KeccakF.code 92 0x2130d0 0xca0f02c0 ∧
    WordOk keccakFBytes Common.KeccakF.code 93 0x2130d4 0xca020136 ∧
    WordOk keccakFBytes Common.KeccakF.code 94 0x2130d8 0x93c8b909 ∧
    WordOk keccakFBytes Common.KeccakF.code 95 0x2130dc 0x93c09408 ∧
    WordOk keccakFBytes Common.KeccakF.code 96 0x2130e0 0x93d672c0 ∧
    WordOk keccakFBytes Common.KeccakF.code 97 0x2130e4 0xca1e0316 ∧
    WordOk keccakFBytes Common.KeccakF.code 98 0x2130e8 0xca0500f8 ∧
    WordOk keccakFBytes Common.KeccakF.code 99 0x2130ec 0xf9402be7 ∧
    WordOk keccakFBytes Common.KeccakF.code 100 0x2130f0 0xca030357 ∧
    WordOk keccakFBytes Common.KeccakF.code 101 0x2130f4 0xca0502a5 ∧
    WordOk keccakFBytes Common.KeccakF.code 102 0x2130f8 0x93d6dada ∧
    WordOk keccakFBytes Common.KeccakF.code 103 0x2130fc 0xca0300e3 ∧
    WordOk keccakFBytes Common.KeccakF.code 104 0x213100 0xf9400fe7 ∧
    WordOk keccakFBytes Common.KeccakF.code 105 0x213104 0x93d7c6f6 ∧
    WordOk keccakFBytes Common.KeccakF.code 106 0x213108 0x93d82317 ∧
    WordOk keccakFBytes Common.KeccakF.code 107 0x21310c 0x93c30878 ∧
    WordOk keccakFBytes Common.KeccakF.code 108 0x213110 0x93c524bb ∧
    WordOk keccakFBytes Common.KeccakF.code 109 0x213114 0xca0f00ef ∧
    WordOk keccakFBytes Common.KeccakF.code 110 0x213118 0x8a310025 ∧
    WordOk keccakFBytes Common.KeccakF.code 111 0x21311c 0xca020382 ∧
    WordOk keccakFBytes Common.KeccakF.code 112 0x213120 0x93cf65f5 ∧
    WordOk keccakFBytes Common.KeccakF.code 113 0x213124 0xf94013ef ∧
    WordOk keccakFBytes Common.KeccakF.code 114 0x213128 0xca0400a7 ∧
    WordOk keccakFBytes Common.KeccakF.code 115 0x21312c 0xb0ffff65 ∧
    WordOk keccakFBytes Common.KeccakF.code 116 0x213130 0x910920a5 ∧
    WordOk keccakFBytes Common.KeccakF.code 117 0x213134 0x93cbf56b ∧
    WordOk keccakFBytes Common.KeccakF.code 118 0x213138 0xca1e01e3 ∧
    WordOk keccakFBytes Common.KeccakF.code 119 0x21313c 0xf94037ef ∧
    WordOk keccakFBytes Common.KeccakF.code 120 0x213140 0x93c25c5c ∧
    WordOk keccakFBytes Common.KeccakF.code 121 0x213144 0x93c3f87e ∧
    WordOk keccakFBytes Common.KeccakF.code 122 0x213148 0x8a210242 ∧
    WordOk keccakFBytes Common.KeccakF.code 123 0x21314c 0x8a320183 ∧
    WordOk keccakFBytes Common.KeccakF.code 124 0x213150 0xf86f68a5 ∧
    WordOk keccakFBytes Common.KeccakF.code 125 0x213154 0xca110042 ∧
    WordOk keccakFBytes Common.KeccakF.code 126 0x213158 0xca010063 ∧
    WordOk keccakFBytes Common.KeccakF.code 127 0x21315c 0x8a2c0081 :=
  ⟨keccakF_w64, keccakF_w65, keccakF_w66, keccakF_w67, keccakF_w68, keccakF_w69, keccakF_w70,
    keccakF_w71, keccakF_w72, keccakF_w73, keccakF_w74, keccakF_w75, keccakF_w76, keccakF_w77,
    keccakF_w78, keccakF_w79, keccakF_w80, keccakF_w81, keccakF_w82, keccakF_w83, keccakF_w84,
    keccakF_w85, keccakF_w86, keccakF_w87, keccakF_w88, keccakF_w89, keccakF_w90, keccakF_w91,
    keccakF_w92, keccakF_w93, keccakF_w94, keccakF_w95, keccakF_w96, keccakF_w97, keccakF_w98,
    keccakF_w99, keccakF_w100, keccakF_w101, keccakF_w102, keccakF_w103, keccakF_w104, keccakF_w105,
    keccakF_w106, keccakF_w107, keccakF_w108, keccakF_w109, keccakF_w110, keccakF_w111,
    keccakF_w112, keccakF_w113, keccakF_w114, keccakF_w115, keccakF_w116, keccakF_w117,
    keccakF_w118, keccakF_w119, keccakF_w120, keccakF_w121, keccakF_w122, keccakF_w123,
    keccakF_w124, keccakF_w125, keccakF_w126, keccakF_w127⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.keccakF_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.keccakF_words1
