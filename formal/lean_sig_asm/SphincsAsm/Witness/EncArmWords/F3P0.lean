module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F3Bytes

/-!
# Words 0 to 63 of `Common.KeccakF.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem keccakF_w0 : WordOk keccakFBytes Common.KeccakF.code 0 0x212f60 0xd10303ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem keccakF_w1 : WordOk keccakFBytes Common.KeccakF.code 1 0x212f64 0xa9076ffc := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w2 : WordOk keccakFBytes Common.KeccakF.code 2 0x212f68 0xa90867fa := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w3 : WordOk keccakFBytes Common.KeccakF.code 3 0x212f6c 0xa9095ff8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w4 : WordOk keccakFBytes Common.KeccakF.code 4 0x212f70 0xa90a57f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w5 : WordOk keccakFBytes Common.KeccakF.code 5 0x212f74 0xa90b4ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w6 : WordOk keccakFBytes Common.KeccakF.code 6 0x212f78 0xa942200f := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w7 : WordOk keccakFBytes Common.KeccakF.code 7 0x212f7c 0xaa1f03f1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w8 : WordOk keccakFBytes Common.KeccakF.code 8 0x212f80 0xa9474805 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w9 : WordOk keccakFBytes Common.KeccakF.code 9 0x212f84 0xf940601b := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w10 : WordOk keccakFBytes Common.KeccakF.code 10 0x212f88 0xa9402809 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w11 : WordOk keccakFBytes Common.KeccakF.code 11 0x212f8c 0xf90007e0 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w12 : WordOk keccakFBytes Common.KeccakF.code 12 0x212f90 0xaa0f03f6 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w13 : WordOk keccakFBytes Common.KeccakF.code 13 0x212f94 0xf90027e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w14 : WordOk keccakFBytes Common.KeccakF.code 14 0x212f98 0xa945080b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w15 : WordOk keccakFBytes Common.KeccakF.code 15 0x212f9c 0xa9433404 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w16 : WordOk keccakFBytes Common.KeccakF.code 16 0x212fa0 0xca090108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w17 : WordOk keccakFBytes Common.KeccakF.code 17 0x212fa4 0xa9480c13 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w18 : WordOk keccakFBytes Common.KeccakF.code 18 0x212fa8 0xa905fbea := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w19 : WordOk keccakFBytes Common.KeccakF.code 19 0x212fac 0xa902a7eb := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w20 : WordOk keccakFBytes Common.KeccakF.code 20 0x212fb0 0xca120169 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w21 : WordOk keccakFBytes Common.KeccakF.code 21 0x212fb4 0xa941380b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w22 : WordOk keccakFBytes Common.KeccakF.code 22 0x212fb8 0xca090108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w23 : WordOk keccakFBytes Common.KeccakF.code 23 0x212fbc 0xa9461c01 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w24 : WordOk keccakFBytes Common.KeccakF.code 24 0x212fc0 0xca0a0089 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w25 : WordOk keccakFBytes Common.KeccakF.code 25 0x212fc4 0xa9495019 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w26 : WordOk keccakFBytes Common.KeccakF.code 26 0x212fc8 0xca13004a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w27 : WordOk keccakFBytes Common.KeccakF.code 27 0x212fcc 0xa944180c := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w28 : WordOk keccakFBytes Common.KeccakF.code 28 0x212fd0 0xca0a0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w29 : WordOk keccakFBytes Common.KeccakF.code 29 0x212fd4 0xf9002beb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w30 : WordOk keccakFBytes Common.KeccakF.code 30 0x212fd8 0xca0b01aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w31 : WordOk keccakFBytes Common.KeccakF.code 31 0x212fdc 0xca03002b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w32 : WordOk keccakFBytes Common.KeccakF.code 32 0x212fe0 0xa94a5417 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w33 : WordOk keccakFBytes Common.KeccakF.code 33 0x212fe4 0xca0b014a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w34 : WordOk keccakFBytes Common.KeccakF.code 34 0x212fe8 0xa903b7ee := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w35 : WordOk keccakFBytes Common.KeccakF.code 35 0x212fec 0xa94b6010 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w36 : WordOk keccakFBytes Common.KeccakF.code 36 0x212ff0 0xca0e018b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w37 : WordOk keccakFBytes Common.KeccakF.code 37 0x212ff4 0xca1900ed := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w38 : WordOk keccakFBytes Common.KeccakF.code 38 0x212ff8 0xca1400ae := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w39 : WordOk keccakFBytes Common.KeccakF.code 39 0x212ffc 0xca0d016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w40 : WordOk keccakFBytes Common.KeccakF.code 40 0x213000 0xca0f00cd := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w41 : WordOk keccakFBytes Common.KeccakF.code 41 0x213004 0xca17011c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w42 : WordOk keccakFBytes Common.KeccakF.code 42 0x213008 0xca0e01ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w43 : WordOk keccakFBytes Common.KeccakF.code 43 0x21300c 0xca15013e := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w44 : WordOk keccakFBytes Common.KeccakF.code 44 0x213010 0xca100148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w45 : WordOk keccakFBytes Common.KeccakF.code 45 0x213014 0xca18016f := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w46 : WordOk keccakFBytes Common.KeccakF.code 46 0x213018 0xca1b01a0 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w47 : WordOk keccakFBytes Common.KeccakF.code 47 0x21301c 0xa90117f8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w48 : WordOk keccakFBytes Common.KeccakF.code 48 0x213020 0xaa0203f8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w49 : WordOk keccakFBytes Common.KeccakF.code 49 0x213024 0xcadefc02 := by
  word_ok (apply Encodes.eor_s .ROR)

set_option maxRecDepth 100000 in
theorem keccakF_w50 : WordOk keccakFBytes Common.KeccakF.code 50 0x213028 0xaa0303fa := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w51 : WordOk keccakFBytes Common.KeccakF.code 51 0x21302c 0xcacfffc3 := by
  word_ok (apply Encodes.eor_s .ROR)

set_option maxRecDepth 100000 in
theorem keccakF_w52 : WordOk keccakFBytes Common.KeccakF.code 52 0x213030 0xcac8ff9e := by
  word_ok (apply Encodes.eor_s .ROR)

set_option maxRecDepth 100000 in
theorem keccakF_w53 : WordOk keccakFBytes Common.KeccakF.code 53 0x213034 0xcac0fd05 := by
  word_ok (apply Encodes.eor_s .ROR)

set_option maxRecDepth 100000 in
theorem keccakF_w54 : WordOk keccakFBytes Common.KeccakF.code 54 0x213038 0xf9401be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w55 : WordOk keccakFBytes Common.KeccakF.code 55 0x21303c 0xf90013f5 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w56 : WordOk keccakFBytes Common.KeccakF.code 56 0x213040 0xaa0c03f5 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w57 : WordOk keccakFBytes Common.KeccakF.code 57 0x213044 0xcadcfdef := by
  word_ok (apply Encodes.eor_s .ROR)

set_option maxRecDepth 100000 in
theorem keccakF_w58 : WordOk keccakFBytes Common.KeccakF.code 58 0x213048 0xca030029 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w59 : WordOk keccakFBytes Common.KeccakF.code 59 0x21304c 0xca02010c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w60 : WordOk keccakFBytes Common.KeccakF.code 60 0x213050 0xca1e0088 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w61 : WordOk keccakFBytes Common.KeccakF.code 61 0x213054 0xca05032a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w62 : WordOk keccakFBytes Common.KeccakF.code 62 0x213058 0x93c85104 := by
  word_ok (apply Encodes.extr)

set_option maxRecDepth 100000 in
theorem keccakF_w63 : WordOk keccakFBytes Common.KeccakF.code 63 0x21305c 0xf9401fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 0 to 63. -/
theorem keccakF_words0 :
    WordOk keccakFBytes Common.KeccakF.code 0 0x212f60 0xd10303ff ∧
    WordOk keccakFBytes Common.KeccakF.code 1 0x212f64 0xa9076ffc ∧
    WordOk keccakFBytes Common.KeccakF.code 2 0x212f68 0xa90867fa ∧
    WordOk keccakFBytes Common.KeccakF.code 3 0x212f6c 0xa9095ff8 ∧
    WordOk keccakFBytes Common.KeccakF.code 4 0x212f70 0xa90a57f6 ∧
    WordOk keccakFBytes Common.KeccakF.code 5 0x212f74 0xa90b4ff4 ∧
    WordOk keccakFBytes Common.KeccakF.code 6 0x212f78 0xa942200f ∧
    WordOk keccakFBytes Common.KeccakF.code 7 0x212f7c 0xaa1f03f1 ∧
    WordOk keccakFBytes Common.KeccakF.code 8 0x212f80 0xa9474805 ∧
    WordOk keccakFBytes Common.KeccakF.code 9 0x212f84 0xf940601b ∧
    WordOk keccakFBytes Common.KeccakF.code 10 0x212f88 0xa9402809 ∧
    WordOk keccakFBytes Common.KeccakF.code 11 0x212f8c 0xf90007e0 ∧
    WordOk keccakFBytes Common.KeccakF.code 12 0x212f90 0xaa0f03f6 ∧
    WordOk keccakFBytes Common.KeccakF.code 13 0x212f94 0xf90027e8 ∧
    WordOk keccakFBytes Common.KeccakF.code 14 0x212f98 0xa945080b ∧
    WordOk keccakFBytes Common.KeccakF.code 15 0x212f9c 0xa9433404 ∧
    WordOk keccakFBytes Common.KeccakF.code 16 0x212fa0 0xca090108 ∧
    WordOk keccakFBytes Common.KeccakF.code 17 0x212fa4 0xa9480c13 ∧
    WordOk keccakFBytes Common.KeccakF.code 18 0x212fa8 0xa905fbea ∧
    WordOk keccakFBytes Common.KeccakF.code 19 0x212fac 0xa902a7eb ∧
    WordOk keccakFBytes Common.KeccakF.code 20 0x212fb0 0xca120169 ∧
    WordOk keccakFBytes Common.KeccakF.code 21 0x212fb4 0xa941380b ∧
    WordOk keccakFBytes Common.KeccakF.code 22 0x212fb8 0xca090108 ∧
    WordOk keccakFBytes Common.KeccakF.code 23 0x212fbc 0xa9461c01 ∧
    WordOk keccakFBytes Common.KeccakF.code 24 0x212fc0 0xca0a0089 ∧
    WordOk keccakFBytes Common.KeccakF.code 25 0x212fc4 0xa9495019 ∧
    WordOk keccakFBytes Common.KeccakF.code 26 0x212fc8 0xca13004a ∧
    WordOk keccakFBytes Common.KeccakF.code 27 0x212fcc 0xa944180c ∧
    WordOk keccakFBytes Common.KeccakF.code 28 0x212fd0 0xca0a0129 ∧
    WordOk keccakFBytes Common.KeccakF.code 29 0x212fd4 0xf9002beb ∧
    WordOk keccakFBytes Common.KeccakF.code 30 0x212fd8 0xca0b01aa ∧
    WordOk keccakFBytes Common.KeccakF.code 31 0x212fdc 0xca03002b ∧
    WordOk keccakFBytes Common.KeccakF.code 32 0x212fe0 0xa94a5417 ∧
    WordOk keccakFBytes Common.KeccakF.code 33 0x212fe4 0xca0b014a ∧
    WordOk keccakFBytes Common.KeccakF.code 34 0x212fe8 0xa903b7ee ∧
    WordOk keccakFBytes Common.KeccakF.code 35 0x212fec 0xa94b6010 ∧
    WordOk keccakFBytes Common.KeccakF.code 36 0x212ff0 0xca0e018b ∧
    WordOk keccakFBytes Common.KeccakF.code 37 0x212ff4 0xca1900ed ∧
    WordOk keccakFBytes Common.KeccakF.code 38 0x212ff8 0xca1400ae ∧
    WordOk keccakFBytes Common.KeccakF.code 39 0x212ffc 0xca0d016b ∧
    WordOk keccakFBytes Common.KeccakF.code 40 0x213000 0xca0f00cd ∧
    WordOk keccakFBytes Common.KeccakF.code 41 0x213004 0xca17011c ∧
    WordOk keccakFBytes Common.KeccakF.code 42 0x213008 0xca0e01ad ∧
    WordOk keccakFBytes Common.KeccakF.code 43 0x21300c 0xca15013e ∧
    WordOk keccakFBytes Common.KeccakF.code 44 0x213010 0xca100148 ∧
    WordOk keccakFBytes Common.KeccakF.code 45 0x213014 0xca18016f ∧
    WordOk keccakFBytes Common.KeccakF.code 46 0x213018 0xca1b01a0 ∧
    WordOk keccakFBytes Common.KeccakF.code 47 0x21301c 0xa90117f8 ∧
    WordOk keccakFBytes Common.KeccakF.code 48 0x213020 0xaa0203f8 ∧
    WordOk keccakFBytes Common.KeccakF.code 49 0x213024 0xcadefc02 ∧
    WordOk keccakFBytes Common.KeccakF.code 50 0x213028 0xaa0303fa ∧
    WordOk keccakFBytes Common.KeccakF.code 51 0x21302c 0xcacfffc3 ∧
    WordOk keccakFBytes Common.KeccakF.code 52 0x213030 0xcac8ff9e ∧
    WordOk keccakFBytes Common.KeccakF.code 53 0x213034 0xcac0fd05 ∧
    WordOk keccakFBytes Common.KeccakF.code 54 0x213038 0xf9401be8 ∧
    WordOk keccakFBytes Common.KeccakF.code 55 0x21303c 0xf90013f5 ∧
    WordOk keccakFBytes Common.KeccakF.code 56 0x213040 0xaa0c03f5 ∧
    WordOk keccakFBytes Common.KeccakF.code 57 0x213044 0xcadcfdef ∧
    WordOk keccakFBytes Common.KeccakF.code 58 0x213048 0xca030029 ∧
    WordOk keccakFBytes Common.KeccakF.code 59 0x21304c 0xca02010c ∧
    WordOk keccakFBytes Common.KeccakF.code 60 0x213050 0xca1e0088 ∧
    WordOk keccakFBytes Common.KeccakF.code 61 0x213054 0xca05032a ∧
    WordOk keccakFBytes Common.KeccakF.code 62 0x213058 0x93c85104 ∧
    WordOk keccakFBytes Common.KeccakF.code 63 0x21305c 0xf9401fe8 :=
  ⟨keccakF_w0, keccakF_w1, keccakF_w2, keccakF_w3, keccakF_w4, keccakF_w5, keccakF_w6, keccakF_w7,
    keccakF_w8, keccakF_w9, keccakF_w10, keccakF_w11, keccakF_w12, keccakF_w13, keccakF_w14,
    keccakF_w15, keccakF_w16, keccakF_w17, keccakF_w18, keccakF_w19, keccakF_w20, keccakF_w21,
    keccakF_w22, keccakF_w23, keccakF_w24, keccakF_w25, keccakF_w26, keccakF_w27, keccakF_w28,
    keccakF_w29, keccakF_w30, keccakF_w31, keccakF_w32, keccakF_w33, keccakF_w34, keccakF_w35,
    keccakF_w36, keccakF_w37, keccakF_w38, keccakF_w39, keccakF_w40, keccakF_w41, keccakF_w42,
    keccakF_w43, keccakF_w44, keccakF_w45, keccakF_w46, keccakF_w47, keccakF_w48, keccakF_w49,
    keccakF_w50, keccakF_w51, keccakF_w52, keccakF_w53, keccakF_w54, keccakF_w55, keccakF_w56,
    keccakF_w57, keccakF_w58, keccakF_w59, keccakF_w60, keccakF_w61, keccakF_w62, keccakF_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.keccakF_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.keccakF_words0
