module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 0 to 63 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w0 : WordOk wotsBytes Sphincs.WotsLeaf.code 0 0x2136d8 0xa9ba7bfd := by
  word_ok (apply Encodes.stp64 (some .Pre))

set_option maxRecDepth 100000 in
theorem wots_w1 : WordOk wotsBytes Sphincs.WotsLeaf.code 1 0x2136dc 0xa9016ffc := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w2 : WordOk wotsBytes Sphincs.WotsLeaf.code 2 0x2136e0 0xa90267fa := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w3 : WordOk wotsBytes Sphincs.WotsLeaf.code 3 0x2136e4 0xa9035ff8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w4 : WordOk wotsBytes Sphincs.WotsLeaf.code 4 0x2136e8 0xa90457f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w5 : WordOk wotsBytes Sphincs.WotsLeaf.code 5 0x2136ec 0xa9054ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w6 : WordOk wotsBytes Sphincs.WotsLeaf.code 6 0x2136f0 0x910003fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w7 : WordOk wotsBytes Sphincs.WotsLeaf.code 7 0x2136f4 0xd13783ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w8 : WordOk wotsBytes Sphincs.WotsLeaf.code 8 0x2136f8 0xf94003ff := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w9 : WordOk wotsBytes Sphincs.WotsLeaf.code 9 0x2136fc 0xa9402428 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w10 : WordOk wotsBytes Sphincs.WotsLeaf.code 10 0x213700 0x911c23f5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w11 : WordOk wotsBytes Sphincs.WotsLeaf.code 11 0x213704 0x7940202a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w12 : WordOk wotsBytes Sphincs.WotsLeaf.code 12 0x213708 0xaa0103f4 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w13 : WordOk wotsBytes Sphincs.WotsLeaf.code 13 0x21370c 0x3940004b := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w14 : WordOk wotsBytes Sphincs.WotsLeaf.code 14 0x213710 0xa91817e0 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w15 : WordOk wotsBytes Sphincs.WotsLeaf.code 15 0x213714 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w16 : WordOk wotsBytes Sphincs.WotsLeaf.code 16 0x213718 0xf90387e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w17 : WordOk wotsBytes Sphincs.WotsLeaf.code 17 0x21371c 0xf9400448 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w18 : WordOk wotsBytes Sphincs.WotsLeaf.code 18 0x213720 0x911c23e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w19 : WordOk wotsBytes Sphincs.WotsLeaf.code 19 0x213724 0xf9038be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w20 : WordOk wotsBytes Sphincs.WotsLeaf.code 20 0x213728 0xb9401049 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w21 : WordOk wotsBytes Sphincs.WotsLeaf.code 21 0x21372c 0x9107e3f6 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w22 : WordOk wotsBytes Sphincs.WotsLeaf.code 22 0x213730 0xdac00d08 := by
  word_ok (apply Encodes.rev_x)

set_option maxRecDepth 100000 in
theorem wots_w23 : WordOk wotsBytes Sphincs.WotsLeaf.code 23 0x213734 0xf900d7e2 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w24 : WordOk wotsBytes Sphincs.WotsLeaf.code 24 0x213738 0x528007c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w25 : WordOk wotsBytes Sphincs.WotsLeaf.code 25 0x21373c 0xf9000be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w26 : WordOk wotsBytes Sphincs.WotsLeaf.code 26 0x213740 0x5ac00929 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem wots_w27 : WordOk wotsBytes Sphincs.WotsLeaf.code 27 0x213744 0xf80132a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w28 : WordOk wotsBytes Sphincs.WotsLeaf.code 28 0x213748 0x528000e8 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w29 : WordOk wotsBytes Sphincs.WotsLeaf.code 29 0x21374c 0x391c8fe8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w30 : WordOk wotsBytes Sphincs.WotsLeaf.code 30 0x213750 0xb9000fe9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w31 : WordOk wotsBytes Sphincs.WotsLeaf.code 31 0x213754 0xb90727e9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w32 : WordOk wotsBytes Sphincs.WotsLeaf.code 32 0x213758 0xa9402468 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w33 : WordOk wotsBytes Sphincs.WotsLeaf.code 33 0x21375c 0x790e33ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w34 : WordOk wotsBytes Sphincs.WotsLeaf.code 34 0x213760 0xb9001feb := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w35 : WordOk wotsBytes Sphincs.WotsLeaf.code 35 0x213764 0xf9039be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w36 : WordOk wotsBytes Sphincs.WotsLeaf.code 36 0x213768 0x79402068 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w37 : WordOk wotsBytes Sphincs.WotsLeaf.code 37 0x21376c 0xf9039fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w38 : WordOk wotsBytes Sphincs.WotsLeaf.code 38 0x213770 0x5ac00889 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem wots_w39 : WordOk wotsBytes Sphincs.WotsLeaf.code 39 0x213774 0x391c6beb := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w40 : WordOk wotsBytes Sphincs.WotsLeaf.code 40 0x213778 0xf90397ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w41 : WordOk wotsBytes Sphincs.WotsLeaf.code 41 0x21377c 0x790e83e8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w42 : WordOk wotsBytes Sphincs.WotsLeaf.code 42 0x213780 0xb803a2a9 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem wots_w43 : WordOk wotsBytes Sphincs.WotsLeaf.code 43 0x213784 0x97fffedb := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w44 : WordOk wotsBytes Sphincs.WotsLeaf.code 44 0x213788 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w45 : WordOk wotsBytes Sphincs.WotsLeaf.code 45 0x21378c 0x384016c9 := by
  word_ok (apply Encodes.ldrb_post)

set_option maxRecDepth 100000 in
theorem wots_w46 : WordOk wotsBytes Sphincs.WotsLeaf.code 46 0x213790 0x8b0802ab := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w47 : WordOk wotsBytes Sphincs.WotsLeaf.code 47 0x213794 0x91001108 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w48 : WordOk wotsBytes Sphincs.WotsLeaf.code 48 0x213798 0x53067d2a := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem wots_w49 : WordOk wotsBytes Sphincs.WotsLeaf.code 49 0x21379c 0x5304152c := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem wots_w50 : WordOk wotsBytes Sphincs.WotsLeaf.code 50 0x2137a0 0x53020d2d := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem wots_w51 : WordOk wotsBytes Sphincs.WotsLeaf.code 51 0x2137a4 0xf101211f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w52 : WordOk wotsBytes Sphincs.WotsLeaf.code 52 0x2137a8 0x12000529 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem wots_w53 : WordOk wotsBytes Sphincs.WotsLeaf.code 53 0x2137ac 0x3900016a := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w54 : WordOk wotsBytes Sphincs.WotsLeaf.code 54 0x2137b0 0x3900056c := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w55 : WordOk wotsBytes Sphincs.WotsLeaf.code 55 0x2137b4 0x3900096d := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w56 : WordOk wotsBytes Sphincs.WotsLeaf.code 56 0x2137b8 0x39000d69 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w57 : WordOk wotsBytes Sphincs.WotsLeaf.code 57 0x2137bc 0x54fffe81 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w58 : WordOk wotsBytes Sphincs.WotsLeaf.code 58 0x2137c0 0x395c23e8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w59 : WordOk wotsBytes Sphincs.WotsLeaf.code 59 0x2137c4 0x395c27e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w60 : WordOk wotsBytes Sphincs.WotsLeaf.code 60 0x2137c8 0x395c2bea := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w61 : WordOk wotsBytes Sphincs.WotsLeaf.code 61 0x2137cc 0x395c2feb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w62 : WordOk wotsBytes Sphincs.WotsLeaf.code 62 0x2137d0 0x395c33ec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w63 : WordOk wotsBytes Sphincs.WotsLeaf.code 63 0x2137d4 0x395c37ed := by
  word_ok (apply Encodes.ldrb_uimm)

/-- Words 0 to 63. -/
theorem wots_words0 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 0 0x2136d8 0xa9ba7bfd ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 1 0x2136dc 0xa9016ffc ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 2 0x2136e0 0xa90267fa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 3 0x2136e4 0xa9035ff8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 4 0x2136e8 0xa90457f6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 5 0x2136ec 0xa9054ff4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 6 0x2136f0 0x910003fd ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 7 0x2136f4 0xd13783ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 8 0x2136f8 0xf94003ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 9 0x2136fc 0xa9402428 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 10 0x213700 0x911c23f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 11 0x213704 0x7940202a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 12 0x213708 0xaa0103f4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 13 0x21370c 0x3940004b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 14 0x213710 0xa91817e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 15 0x213714 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 16 0x213718 0xf90387e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 17 0x21371c 0xf9400448 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 18 0x213720 0x911c23e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 19 0x213724 0xf9038be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 20 0x213728 0xb9401049 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 21 0x21372c 0x9107e3f6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 22 0x213730 0xdac00d08 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 23 0x213734 0xf900d7e2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 24 0x213738 0x528007c2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 25 0x21373c 0xf9000be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 26 0x213740 0x5ac00929 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 27 0x213744 0xf80132a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 28 0x213748 0x528000e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 29 0x21374c 0x391c8fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 30 0x213750 0xb9000fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 31 0x213754 0xb90727e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 32 0x213758 0xa9402468 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 33 0x21375c 0x790e33ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 34 0x213760 0xb9001feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 35 0x213764 0xf9039be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 36 0x213768 0x79402068 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 37 0x21376c 0xf9039fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 38 0x213770 0x5ac00889 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 39 0x213774 0x391c6beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 40 0x213778 0xf90397ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 41 0x21377c 0x790e83e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 42 0x213780 0xb803a2a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 43 0x213784 0x97fffedb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 44 0x213788 0xaa1f03e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 45 0x21378c 0x384016c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 46 0x213790 0x8b0802ab ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 47 0x213794 0x91001108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 48 0x213798 0x53067d2a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 49 0x21379c 0x5304152c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 50 0x2137a0 0x53020d2d ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 51 0x2137a4 0xf101211f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 52 0x2137a8 0x12000529 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 53 0x2137ac 0x3900016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 54 0x2137b0 0x3900056c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 55 0x2137b4 0x3900096d ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 56 0x2137b8 0x39000d69 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 57 0x2137bc 0x54fffe81 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 58 0x2137c0 0x395c23e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 59 0x2137c4 0x395c27e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 60 0x2137c8 0x395c2bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 61 0x2137cc 0x395c2feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 62 0x2137d0 0x395c33ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 63 0x2137d4 0x395c37ed :=
  ⟨wots_w0, wots_w1, wots_w2, wots_w3, wots_w4, wots_w5, wots_w6, wots_w7, wots_w8, wots_w9,
    wots_w10, wots_w11, wots_w12, wots_w13, wots_w14, wots_w15, wots_w16, wots_w17, wots_w18,
    wots_w19, wots_w20, wots_w21, wots_w22, wots_w23, wots_w24, wots_w25, wots_w26, wots_w27,
    wots_w28, wots_w29, wots_w30, wots_w31, wots_w32, wots_w33, wots_w34, wots_w35, wots_w36,
    wots_w37, wots_w38, wots_w39, wots_w40, wots_w41, wots_w42, wots_w43, wots_w44, wots_w45,
    wots_w46, wots_w47, wots_w48, wots_w49, wots_w50, wots_w51, wots_w52, wots_w53, wots_w54,
    wots_w55, wots_w56, wots_w57, wots_w58, wots_w59, wots_w60, wots_w61, wots_w62, wots_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words0
