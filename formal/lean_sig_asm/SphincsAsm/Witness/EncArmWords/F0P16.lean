module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1024 to 1087 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1024 : WordOk verifyBytes Sphincs.SphincsVerify.code 1024 0x211744 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1025 : WordOk verifyBytes Sphincs.SphincsVerify.code 1025 0x211748 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1026 : WordOk verifyBytes Sphincs.SphincsVerify.code 1026 0x21174c 0xf9550beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1027 : WordOk verifyBytes Sphincs.SphincsVerify.code 1027 0x211750 0xf91497e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1028 : WordOk verifyBytes Sphincs.SphincsVerify.code 1028 0x211754 0xf954a3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1029 : WordOk verifyBytes Sphincs.SphincsVerify.code 1029 0x211758 0xf9550fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1030 : WordOk verifyBytes Sphincs.SphincsVerify.code 1030 0x21175c 0xf9149be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1031 : WordOk verifyBytes Sphincs.SphincsVerify.code 1031 0x211760 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1032 : WordOk verifyBytes Sphincs.SphincsVerify.code 1032 0x211764 0xf954a7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1033 : WordOk verifyBytes Sphincs.SphincsVerify.code 1033 0x211768 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1034 : WordOk verifyBytes Sphincs.SphincsVerify.code 1034 0x21176c 0xf95513f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1035 : WordOk verifyBytes Sphincs.SphincsVerify.code 1035 0x211770 0xf954abec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1036 : WordOk verifyBytes Sphincs.SphincsVerify.code 1036 0x211774 0xf954afed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1037 : WordOk verifyBytes Sphincs.SphincsVerify.code 1037 0x211778 0xf95517ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1038 : WordOk verifyBytes Sphincs.SphincsVerify.code 1038 0x21177c 0xf954b3e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1039 : WordOk verifyBytes Sphincs.SphincsVerify.code 1039 0x211780 0xf914a3e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1040 : WordOk verifyBytes Sphincs.SphincsVerify.code 1040 0x211784 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1041 : WordOk verifyBytes Sphincs.SphincsVerify.code 1041 0x211788 0xf9551bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1042 : WordOk verifyBytes Sphincs.SphincsVerify.code 1042 0x21178c 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1043 : WordOk verifyBytes Sphincs.SphincsVerify.code 1043 0x211790 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1044 : WordOk verifyBytes Sphincs.SphincsVerify.code 1044 0x211794 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1045 : WordOk verifyBytes Sphincs.SphincsVerify.code 1045 0x211798 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1046 : WordOk verifyBytes Sphincs.SphincsVerify.code 1046 0x21179c 0xf9149fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1047 : WordOk verifyBytes Sphincs.SphincsVerify.code 1047 0x2117a0 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1048 : WordOk verifyBytes Sphincs.SphincsVerify.code 1048 0x2117a4 0xf9551fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1049 : WordOk verifyBytes Sphincs.SphincsVerify.code 1049 0x2117a8 0xf914a7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1050 : WordOk verifyBytes Sphincs.SphincsVerify.code 1050 0x2117ac 0xf954bbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1051 : WordOk verifyBytes Sphincs.SphincsVerify.code 1051 0x2117b0 0xf954b7ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1052 : WordOk verifyBytes Sphincs.SphincsVerify.code 1052 0x2117b4 0xf95523ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1053 : WordOk verifyBytes Sphincs.SphincsVerify.code 1053 0x2117b8 0xf914abe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1054 : WordOk verifyBytes Sphincs.SphincsVerify.code 1054 0x2117bc 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1055 : WordOk verifyBytes Sphincs.SphincsVerify.code 1055 0x2117c0 0xf954bfe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1056 : WordOk verifyBytes Sphincs.SphincsVerify.code 1056 0x2117c4 0xf914afea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1057 : WordOk verifyBytes Sphincs.SphincsVerify.code 1057 0x2117c8 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1058 : WordOk verifyBytes Sphincs.SphincsVerify.code 1058 0x2117cc 0xf95527ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1059 : WordOk verifyBytes Sphincs.SphincsVerify.code 1059 0x2117d0 0xf914b3eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1060 : WordOk verifyBytes Sphincs.SphincsVerify.code 1060 0x2117d4 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1061 : WordOk verifyBytes Sphincs.SphincsVerify.code 1061 0x2117d8 0xf954c3eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1062 : WordOk verifyBytes Sphincs.SphincsVerify.code 1062 0x2117dc 0xf9552bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1063 : WordOk verifyBytes Sphincs.SphincsVerify.code 1063 0x2117e0 0xf914bbe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1064 : WordOk verifyBytes Sphincs.SphincsVerify.code 1064 0x2117e4 0xf954c7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1065 : WordOk verifyBytes Sphincs.SphincsVerify.code 1065 0x2117e8 0xf954cff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1066 : WordOk verifyBytes Sphincs.SphincsVerify.code 1066 0x2117ec 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1067 : WordOk verifyBytes Sphincs.SphincsVerify.code 1067 0x2117f0 0xf914b7ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1068 : WordOk verifyBytes Sphincs.SphincsVerify.code 1068 0x2117f4 0xf9552feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1069 : WordOk verifyBytes Sphincs.SphincsVerify.code 1069 0x2117f8 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1070 : WordOk verifyBytes Sphincs.SphincsVerify.code 1070 0x2117fc 0xf914bfe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1071 : WordOk verifyBytes Sphincs.SphincsVerify.code 1071 0x211800 0xf954cbe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1072 : WordOk verifyBytes Sphincs.SphincsVerify.code 1072 0x211804 0xf95533ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1073 : WordOk verifyBytes Sphincs.SphincsVerify.code 1073 0x211808 0xf914c7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1074 : WordOk verifyBytes Sphincs.SphincsVerify.code 1074 0x21180c 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1075 : WordOk verifyBytes Sphincs.SphincsVerify.code 1075 0x211810 0xf914c3ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1076 : WordOk verifyBytes Sphincs.SphincsVerify.code 1076 0x211814 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1077 : WordOk verifyBytes Sphincs.SphincsVerify.code 1077 0x211818 0xf914cbe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1078 : WordOk verifyBytes Sphincs.SphincsVerify.code 1078 0x21181c 0xf914cfe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1079 : WordOk verifyBytes Sphincs.SphincsVerify.code 1079 0x211820 0x940005d0 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1080 : WordOk verifyBytes Sphincs.SphincsVerify.code 1080 0x211824 0xaa1f03f7 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1081 : WordOk verifyBytes Sphincs.SphincsVerify.code 1081 0x211828 0xf91537ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1082 : WordOk verifyBytes Sphincs.SphincsVerify.code 1082 0x21182c 0x17ffffa3 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem verify_w1083 : WordOk verifyBytes Sphincs.SphincsVerify.code 1083 0x211830 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1084 : WordOk verifyBytes Sphincs.SphincsVerify.code 1084 0x211834 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1085 : WordOk verifyBytes Sphincs.SphincsVerify.code 1085 0x211838 0x52801902 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1086 : WordOk verifyBytes Sphincs.SphincsVerify.code 1086 0x21183c 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1087 : WordOk verifyBytes Sphincs.SphincsVerify.code 1087 0x211840 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

/-- Words 1024 to 1087. -/
theorem verify_words16 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1024 0x211744 0xca080128 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1025 0x211748 0xca1001c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1026 0x21174c 0xf9550beb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1027 0x211750 0xf91497e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1028 0x211754 0xf954a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1029 0x211758 0xf9550fef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1030 0x21175c 0xf9149be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1031 0x211760 0xca0c0149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1032 0x211764 0xf954a7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1033 0x211768 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1034 0x21176c 0xf95513f2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1035 0x211770 0xf954abec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1036 0x211774 0xf954afed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1037 0x211778 0xf95517ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1038 0x21177c 0xf954b3e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1039 0x211780 0xf914a3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1040 0x211784 0xca0b0148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1041 0x211788 0xf9551bf0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1042 0x21178c 0xca1201aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1043 0x211790 0xca0e000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1044 0x211794 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1045 0x211798 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1046 0x21179c 0xf9149fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1047 0x2117a0 0xca0f0189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1048 0x2117a4 0xf9551fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1049 0x2117a8 0xf914a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1050 0x2117ac 0xf954bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1051 0x2117b0 0xf954b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1052 0x2117b4 0xf95523ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1053 0x2117b8 0xf914abe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1054 0x2117bc 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1055 0x2117c0 0xf954bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1056 0x2117c4 0xf914afea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1057 0x2117c8 0xca10018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1058 0x2117cc 0xf95527ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1059 0x2117d0 0xf914b3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1060 0x2117d4 0xca0e0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1061 0x2117d8 0xf954c3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1062 0x2117dc 0xf9552bed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1063 0x2117e0 0xf914bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1064 0x2117e4 0xf954c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1065 0x2117e8 0xf954cff1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1066 0x2117ec 0xca0a016a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1067 0x2117f0 0xf914b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1068 0x2117f4 0xf9552feb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1069 0x2117f8 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1070 0x2117fc 0xf914bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1071 0x211800 0xf954cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1072 0x211804 0xf95533ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1073 0x211808 0xf914c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1074 0x21180c 0xca0b0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1075 0x211810 0xf914c3ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1076 0x211814 0xca0c0228 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1077 0x211818 0xf914cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1078 0x21181c 0xf914cfe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1079 0x211820 0x940005d0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1080 0x211824 0xaa1f03f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1081 0x211828 0xf91537ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1082 0x21182c 0x17ffffa3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1083 0x211830 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1084 0x211834 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1085 0x211838 0x52801902 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1086 0x21183c 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1087 0x211840 0x91246021 :=
  ⟨verify_w1024, verify_w1025, verify_w1026, verify_w1027, verify_w1028, verify_w1029, verify_w1030,
    verify_w1031, verify_w1032, verify_w1033, verify_w1034, verify_w1035, verify_w1036,
    verify_w1037, verify_w1038, verify_w1039, verify_w1040, verify_w1041, verify_w1042,
    verify_w1043, verify_w1044, verify_w1045, verify_w1046, verify_w1047, verify_w1048,
    verify_w1049, verify_w1050, verify_w1051, verify_w1052, verify_w1053, verify_w1054,
    verify_w1055, verify_w1056, verify_w1057, verify_w1058, verify_w1059, verify_w1060,
    verify_w1061, verify_w1062, verify_w1063, verify_w1064, verify_w1065, verify_w1066,
    verify_w1067, verify_w1068, verify_w1069, verify_w1070, verify_w1071, verify_w1072,
    verify_w1073, verify_w1074, verify_w1075, verify_w1076, verify_w1077, verify_w1078,
    verify_w1079, verify_w1080, verify_w1081, verify_w1082, verify_w1083, verify_w1084,
    verify_w1085, verify_w1086, verify_w1087⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words16
