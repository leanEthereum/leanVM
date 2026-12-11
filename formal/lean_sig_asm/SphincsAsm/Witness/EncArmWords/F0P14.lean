module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 896 to 959 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w896 : WordOk verifyBytes Sphincs.SphincsVerify.code 896 0x211544 0x9a883356 := by
  word_ok (apply Encodes.csel .CC)

set_option maxRecDepth 100000 in
theorem verify_w897 : WordOk verifyBytes Sphincs.SphincsVerify.code 897 0x211548 0x8b1702c1 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w898 : WordOk verifyBytes Sphincs.SphincsVerify.code 898 0x21154c 0xeb17003f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w899 : WordOk verifyBytes Sphincs.SphincsVerify.code 899 0x211550 0x54004703 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem verify_w900 : WordOk verifyBytes Sphincs.SphincsVerify.code 900 0x211554 0xf102243f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w901 : WordOk verifyBytes Sphincs.SphincsVerify.code 901 0x211558 0x540046c2 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem verify_w902 : WordOk verifyBytes Sphincs.SphincsVerify.code 902 0x21155c 0x8b170280 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w903 : WordOk verifyBytes Sphincs.SphincsVerify.code 903 0x211560 0xaa1503e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w904 : WordOk verifyBytes Sphincs.SphincsVerify.code 904 0x211564 0xaa1603e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w905 : WordOk verifyBytes Sphincs.SphincsVerify.code 905 0x211568 0x97fffc51 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w906 : WordOk verifyBytes Sphincs.SphincsVerify.code 906 0x21156c 0xf95537e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w907 : WordOk verifyBytes Sphincs.SphincsVerify.code 907 0x211570 0x8b160117 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w908 : WordOk verifyBytes Sphincs.SphincsVerify.code 908 0x211574 0xf10222ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w909 : WordOk verifyBytes Sphincs.SphincsVerify.code 909 0x211578 0xf91537f7 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w910 : WordOk verifyBytes Sphincs.SphincsVerify.code 910 0x21157c 0x54fffda1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w911 : WordOk verifyBytes Sphincs.SphincsVerify.code 911 0x211580 0xf954f3e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w912 : WordOk verifyBytes Sphincs.SphincsVerify.code 912 0x211584 0xf9548fee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w913 : WordOk verifyBytes Sphincs.SphincsVerify.code 913 0x211588 0xf954f7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w914 : WordOk verifyBytes Sphincs.SphincsVerify.code 914 0x21158c 0xf95493ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w915 : WordOk verifyBytes Sphincs.SphincsVerify.code 915 0x211590 0xf954fbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w916 : WordOk verifyBytes Sphincs.SphincsVerify.code 916 0x211594 0xf954fff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w917 : WordOk verifyBytes Sphincs.SphincsVerify.code 917 0x211598 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w918 : WordOk verifyBytes Sphincs.SphincsVerify.code 918 0x21159c 0xf9549bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w919 : WordOk verifyBytes Sphincs.SphincsVerify.code 919 0x2115a0 0xf95503ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w920 : WordOk verifyBytes Sphincs.SphincsVerify.code 920 0x2115a4 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w921 : WordOk verifyBytes Sphincs.SphincsVerify.code 921 0x2115a8 0xf9148fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w922 : WordOk verifyBytes Sphincs.SphincsVerify.code 922 0x2115ac 0xf95497e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w923 : WordOk verifyBytes Sphincs.SphincsVerify.code 923 0x2115b0 0xf91493ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w924 : WordOk verifyBytes Sphincs.SphincsVerify.code 924 0x2115b4 0xf9549fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w925 : WordOk verifyBytes Sphincs.SphincsVerify.code 925 0x2115b8 0xf95507ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w926 : WordOk verifyBytes Sphincs.SphincsVerify.code 926 0x2115bc 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w927 : WordOk verifyBytes Sphincs.SphincsVerify.code 927 0x2115c0 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w928 : WordOk verifyBytes Sphincs.SphincsVerify.code 928 0x2115c4 0xf9550beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w929 : WordOk verifyBytes Sphincs.SphincsVerify.code 929 0x2115c8 0xf91497e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w930 : WordOk verifyBytes Sphincs.SphincsVerify.code 930 0x2115cc 0xf954a3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w931 : WordOk verifyBytes Sphincs.SphincsVerify.code 931 0x2115d0 0xf9550fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w932 : WordOk verifyBytes Sphincs.SphincsVerify.code 932 0x2115d4 0xf9149be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w933 : WordOk verifyBytes Sphincs.SphincsVerify.code 933 0x2115d8 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w934 : WordOk verifyBytes Sphincs.SphincsVerify.code 934 0x2115dc 0xf954a7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w935 : WordOk verifyBytes Sphincs.SphincsVerify.code 935 0x2115e0 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w936 : WordOk verifyBytes Sphincs.SphincsVerify.code 936 0x2115e4 0xf95513f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w937 : WordOk verifyBytes Sphincs.SphincsVerify.code 937 0x2115e8 0xf954abec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w938 : WordOk verifyBytes Sphincs.SphincsVerify.code 938 0x2115ec 0xf954afed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w939 : WordOk verifyBytes Sphincs.SphincsVerify.code 939 0x2115f0 0xf95517ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w940 : WordOk verifyBytes Sphincs.SphincsVerify.code 940 0x2115f4 0xf954b3e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w941 : WordOk verifyBytes Sphincs.SphincsVerify.code 941 0x2115f8 0xf914a3e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w942 : WordOk verifyBytes Sphincs.SphincsVerify.code 942 0x2115fc 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w943 : WordOk verifyBytes Sphincs.SphincsVerify.code 943 0x211600 0xf9551bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w944 : WordOk verifyBytes Sphincs.SphincsVerify.code 944 0x211604 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w945 : WordOk verifyBytes Sphincs.SphincsVerify.code 945 0x211608 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w946 : WordOk verifyBytes Sphincs.SphincsVerify.code 946 0x21160c 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w947 : WordOk verifyBytes Sphincs.SphincsVerify.code 947 0x211610 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w948 : WordOk verifyBytes Sphincs.SphincsVerify.code 948 0x211614 0xf9149fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w949 : WordOk verifyBytes Sphincs.SphincsVerify.code 949 0x211618 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w950 : WordOk verifyBytes Sphincs.SphincsVerify.code 950 0x21161c 0xf9551fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w951 : WordOk verifyBytes Sphincs.SphincsVerify.code 951 0x211620 0xf914a7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w952 : WordOk verifyBytes Sphincs.SphincsVerify.code 952 0x211624 0xf954bbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w953 : WordOk verifyBytes Sphincs.SphincsVerify.code 953 0x211628 0xf954b7ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w954 : WordOk verifyBytes Sphincs.SphincsVerify.code 954 0x21162c 0xf95523ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w955 : WordOk verifyBytes Sphincs.SphincsVerify.code 955 0x211630 0xf914abe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w956 : WordOk verifyBytes Sphincs.SphincsVerify.code 956 0x211634 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w957 : WordOk verifyBytes Sphincs.SphincsVerify.code 957 0x211638 0xf954bfe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w958 : WordOk verifyBytes Sphincs.SphincsVerify.code 958 0x21163c 0xf914afea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w959 : WordOk verifyBytes Sphincs.SphincsVerify.code 959 0x211640 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

/-- Words 896 to 959. -/
theorem verify_words14 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 896 0x211544 0x9a883356 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 897 0x211548 0x8b1702c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 898 0x21154c 0xeb17003f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 899 0x211550 0x54004703 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 900 0x211554 0xf102243f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 901 0x211558 0x540046c2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 902 0x21155c 0x8b170280 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 903 0x211560 0xaa1503e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 904 0x211564 0xaa1603e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 905 0x211568 0x97fffc51 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 906 0x21156c 0xf95537e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 907 0x211570 0x8b160117 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 908 0x211574 0xf10222ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 909 0x211578 0xf91537f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 910 0x21157c 0x54fffda1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 911 0x211580 0xf954f3e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 912 0x211584 0xf9548fee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 913 0x211588 0xf954f7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 914 0x21158c 0xf95493ef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 915 0x211590 0xf954fbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 916 0x211594 0xf954fff0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 917 0x211598 0xca0901c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 918 0x21159c 0xf9549bee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 919 0x2115a0 0xf95503ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 920 0x2115a4 0xca0a01ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 921 0x2115a8 0xf9148fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 922 0x2115ac 0xf95497e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 923 0x2115b0 0xf91493ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 924 0x2115b4 0xf9549fea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 925 0x2115b8 0xf95507ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 926 0x2115bc 0xca080128 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 927 0x2115c0 0xca1001c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 928 0x2115c4 0xf9550beb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 929 0x2115c8 0xf91497e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 930 0x2115cc 0xf954a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 931 0x2115d0 0xf9550fef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 932 0x2115d4 0xf9149be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 933 0x2115d8 0xca0c0149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 934 0x2115dc 0xf954a7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 935 0x2115e0 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 936 0x2115e4 0xf95513f2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 937 0x2115e8 0xf954abec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 938 0x2115ec 0xf954afed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 939 0x2115f0 0xf95517ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 940 0x2115f4 0xf954b3e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 941 0x2115f8 0xf914a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 942 0x2115fc 0xca0b0148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 943 0x211600 0xf9551bf0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 944 0x211604 0xca1201aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 945 0x211608 0xca0e000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 946 0x21160c 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 947 0x211610 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 948 0x211614 0xf9149fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 949 0x211618 0xca0f0189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 950 0x21161c 0xf9551fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 951 0x211620 0xf914a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 952 0x211624 0xf954bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 953 0x211628 0xf954b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 954 0x21162c 0xf95523ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 955 0x211630 0xf914abe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 956 0x211634 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 957 0x211638 0xf954bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 958 0x21163c 0xf914afea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 959 0x211640 0xca10018c :=
  ⟨verify_w896, verify_w897, verify_w898, verify_w899, verify_w900, verify_w901, verify_w902,
    verify_w903, verify_w904, verify_w905, verify_w906, verify_w907, verify_w908, verify_w909,
    verify_w910, verify_w911, verify_w912, verify_w913, verify_w914, verify_w915, verify_w916,
    verify_w917, verify_w918, verify_w919, verify_w920, verify_w921, verify_w922, verify_w923,
    verify_w924, verify_w925, verify_w926, verify_w927, verify_w928, verify_w929, verify_w930,
    verify_w931, verify_w932, verify_w933, verify_w934, verify_w935, verify_w936, verify_w937,
    verify_w938, verify_w939, verify_w940, verify_w941, verify_w942, verify_w943, verify_w944,
    verify_w945, verify_w946, verify_w947, verify_w948, verify_w949, verify_w950, verify_w951,
    verify_w952, verify_w953, verify_w954, verify_w955, verify_w956, verify_w957, verify_w958,
    verify_w959⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words14
