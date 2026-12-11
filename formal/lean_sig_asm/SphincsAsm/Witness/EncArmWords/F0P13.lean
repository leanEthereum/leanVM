module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 832 to 895 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w832 : WordOk verifyBytes Sphincs.SphincsVerify.code 832 0x211444 0xf91497e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w833 : WordOk verifyBytes Sphincs.SphincsVerify.code 833 0x211448 0xf954a3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w834 : WordOk verifyBytes Sphincs.SphincsVerify.code 834 0x21144c 0xf9550fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w835 : WordOk verifyBytes Sphincs.SphincsVerify.code 835 0x211450 0xf9149be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w836 : WordOk verifyBytes Sphincs.SphincsVerify.code 836 0x211454 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w837 : WordOk verifyBytes Sphincs.SphincsVerify.code 837 0x211458 0xf954a7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w838 : WordOk verifyBytes Sphincs.SphincsVerify.code 838 0x21145c 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w839 : WordOk verifyBytes Sphincs.SphincsVerify.code 839 0x211460 0xf95513f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w840 : WordOk verifyBytes Sphincs.SphincsVerify.code 840 0x211464 0xf954abec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w841 : WordOk verifyBytes Sphincs.SphincsVerify.code 841 0x211468 0xf954afed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w842 : WordOk verifyBytes Sphincs.SphincsVerify.code 842 0x21146c 0xf95517ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w843 : WordOk verifyBytes Sphincs.SphincsVerify.code 843 0x211470 0xf954b3e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w844 : WordOk verifyBytes Sphincs.SphincsVerify.code 844 0x211474 0xf914a3e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w845 : WordOk verifyBytes Sphincs.SphincsVerify.code 845 0x211478 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w846 : WordOk verifyBytes Sphincs.SphincsVerify.code 846 0x21147c 0xf9551bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w847 : WordOk verifyBytes Sphincs.SphincsVerify.code 847 0x211480 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w848 : WordOk verifyBytes Sphincs.SphincsVerify.code 848 0x211484 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w849 : WordOk verifyBytes Sphincs.SphincsVerify.code 849 0x211488 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w850 : WordOk verifyBytes Sphincs.SphincsVerify.code 850 0x21148c 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w851 : WordOk verifyBytes Sphincs.SphincsVerify.code 851 0x211490 0xf9149fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w852 : WordOk verifyBytes Sphincs.SphincsVerify.code 852 0x211494 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w853 : WordOk verifyBytes Sphincs.SphincsVerify.code 853 0x211498 0xf9551fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w854 : WordOk verifyBytes Sphincs.SphincsVerify.code 854 0x21149c 0xf914a7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w855 : WordOk verifyBytes Sphincs.SphincsVerify.code 855 0x2114a0 0xf954bbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w856 : WordOk verifyBytes Sphincs.SphincsVerify.code 856 0x2114a4 0xf954b7ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w857 : WordOk verifyBytes Sphincs.SphincsVerify.code 857 0x2114a8 0xf95523ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w858 : WordOk verifyBytes Sphincs.SphincsVerify.code 858 0x2114ac 0xf914abe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w859 : WordOk verifyBytes Sphincs.SphincsVerify.code 859 0x2114b0 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w860 : WordOk verifyBytes Sphincs.SphincsVerify.code 860 0x2114b4 0xf954bfe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w861 : WordOk verifyBytes Sphincs.SphincsVerify.code 861 0x2114b8 0xf914afea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w862 : WordOk verifyBytes Sphincs.SphincsVerify.code 862 0x2114bc 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w863 : WordOk verifyBytes Sphincs.SphincsVerify.code 863 0x2114c0 0xf95527ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w864 : WordOk verifyBytes Sphincs.SphincsVerify.code 864 0x2114c4 0xf914b3eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w865 : WordOk verifyBytes Sphincs.SphincsVerify.code 865 0x2114c8 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w866 : WordOk verifyBytes Sphincs.SphincsVerify.code 866 0x2114cc 0xf954c3eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w867 : WordOk verifyBytes Sphincs.SphincsVerify.code 867 0x2114d0 0xf9552bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w868 : WordOk verifyBytes Sphincs.SphincsVerify.code 868 0x2114d4 0xf914bbe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w869 : WordOk verifyBytes Sphincs.SphincsVerify.code 869 0x2114d8 0xf954c7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w870 : WordOk verifyBytes Sphincs.SphincsVerify.code 870 0x2114dc 0xf954cff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w871 : WordOk verifyBytes Sphincs.SphincsVerify.code 871 0x2114e0 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w872 : WordOk verifyBytes Sphincs.SphincsVerify.code 872 0x2114e4 0xf914b7ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w873 : WordOk verifyBytes Sphincs.SphincsVerify.code 873 0x2114e8 0xf9552feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w874 : WordOk verifyBytes Sphincs.SphincsVerify.code 874 0x2114ec 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w875 : WordOk verifyBytes Sphincs.SphincsVerify.code 875 0x2114f0 0xf914bfe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w876 : WordOk verifyBytes Sphincs.SphincsVerify.code 876 0x2114f4 0xf954cbe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w877 : WordOk verifyBytes Sphincs.SphincsVerify.code 877 0x2114f8 0xf95533ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w878 : WordOk verifyBytes Sphincs.SphincsVerify.code 878 0x2114fc 0xf914c7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w879 : WordOk verifyBytes Sphincs.SphincsVerify.code 879 0x211500 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w880 : WordOk verifyBytes Sphincs.SphincsVerify.code 880 0x211504 0xf914c3ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w881 : WordOk verifyBytes Sphincs.SphincsVerify.code 881 0x211508 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w882 : WordOk verifyBytes Sphincs.SphincsVerify.code 882 0x21150c 0xf914cbe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w883 : WordOk verifyBytes Sphincs.SphincsVerify.code 883 0x211510 0xf914cfe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w884 : WordOk verifyBytes Sphincs.SphincsVerify.code 884 0x211514 0x94000693 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w885 : WordOk verifyBytes Sphincs.SphincsVerify.code 885 0x211518 0xaa1f03f7 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w886 : WordOk verifyBytes Sphincs.SphincsVerify.code 886 0x21151c 0xf91537ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w887 : WordOk verifyBytes Sphincs.SphincsVerify.code 887 0x211520 0x91400ff5 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w888 : WordOk verifyBytes Sphincs.SphincsVerify.code 888 0x211524 0x528002da := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w889 : WordOk verifyBytes Sphincs.SphincsVerify.code 889 0x211528 0x913b02b5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w890 : WordOk verifyBytes Sphincs.SphincsVerify.code 890 0x21152c 0x14000004 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem verify_w891 : WordOk verifyBytes Sphincs.SphincsVerify.code 891 0x211530 0xcb16035a := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w892 : WordOk verifyBytes Sphincs.SphincsVerify.code 892 0x211534 0x8b1602b5 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w893 : WordOk verifyBytes Sphincs.SphincsVerify.code 893 0x211538 0xb4000b9a := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem verify_w894 : WordOk verifyBytes Sphincs.SphincsVerify.code 894 0x21153c 0xcb170328 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w895 : WordOk verifyBytes Sphincs.SphincsVerify.code 895 0x211540 0xeb08035f := by
  word_ok (apply Encodes.subs_s .LSL)

/-- Words 832 to 895. -/
theorem verify_words13 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 832 0x211444 0xf91497e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 833 0x211448 0xf954a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 834 0x21144c 0xf9550fef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 835 0x211450 0xf9149be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 836 0x211454 0xca0c0149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 837 0x211458 0xf954a7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 838 0x21145c 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 839 0x211460 0xf95513f2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 840 0x211464 0xf954abec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 841 0x211468 0xf954afed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 842 0x21146c 0xf95517ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 843 0x211470 0xf954b3e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 844 0x211474 0xf914a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 845 0x211478 0xca0b0148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 846 0x21147c 0xf9551bf0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 847 0x211480 0xca1201aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 848 0x211484 0xca0e000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 849 0x211488 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 850 0x21148c 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 851 0x211490 0xf9149fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 852 0x211494 0xca0f0189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 853 0x211498 0xf9551fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 854 0x21149c 0xf914a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 855 0x2114a0 0xf954bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 856 0x2114a4 0xf954b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 857 0x2114a8 0xf95523ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 858 0x2114ac 0xf914abe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 859 0x2114b0 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 860 0x2114b4 0xf954bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 861 0x2114b8 0xf914afea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 862 0x2114bc 0xca10018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 863 0x2114c0 0xf95527ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 864 0x2114c4 0xf914b3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 865 0x2114c8 0xca0e0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 866 0x2114cc 0xf954c3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 867 0x2114d0 0xf9552bed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 868 0x2114d4 0xf914bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 869 0x2114d8 0xf954c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 870 0x2114dc 0xf954cff1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 871 0x2114e0 0xca0a016a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 872 0x2114e4 0xf914b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 873 0x2114e8 0xf9552feb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 874 0x2114ec 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 875 0x2114f0 0xf914bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 876 0x2114f4 0xf954cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 877 0x2114f8 0xf95533ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 878 0x2114fc 0xf914c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 879 0x211500 0xca0b0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 880 0x211504 0xf914c3ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 881 0x211508 0xca0c0228 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 882 0x21150c 0xf914cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 883 0x211510 0xf914cfe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 884 0x211514 0x94000693 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 885 0x211518 0xaa1f03f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 886 0x21151c 0xf91537ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 887 0x211520 0x91400ff5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 888 0x211524 0x528002da ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 889 0x211528 0x913b02b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 890 0x21152c 0x14000004 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 891 0x211530 0xcb16035a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 892 0x211534 0x8b1602b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 893 0x211538 0xb4000b9a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 894 0x21153c 0xcb170328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 895 0x211540 0xeb08035f :=
  ⟨verify_w832, verify_w833, verify_w834, verify_w835, verify_w836, verify_w837, verify_w838,
    verify_w839, verify_w840, verify_w841, verify_w842, verify_w843, verify_w844, verify_w845,
    verify_w846, verify_w847, verify_w848, verify_w849, verify_w850, verify_w851, verify_w852,
    verify_w853, verify_w854, verify_w855, verify_w856, verify_w857, verify_w858, verify_w859,
    verify_w860, verify_w861, verify_w862, verify_w863, verify_w864, verify_w865, verify_w866,
    verify_w867, verify_w868, verify_w869, verify_w870, verify_w871, verify_w872, verify_w873,
    verify_w874, verify_w875, verify_w876, verify_w877, verify_w878, verify_w879, verify_w880,
    verify_w881, verify_w882, verify_w883, verify_w884, verify_w885, verify_w886, verify_w887,
    verify_w888, verify_w889, verify_w890, verify_w891, verify_w892, verify_w893, verify_w894,
    verify_w895⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words13
