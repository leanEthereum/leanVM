module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1088 to 1151 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1088 : WordOk verifyBytes Sphincs.SphincsVerify.code 1088 0x211844 0x97fffb9a := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1089 : WordOk verifyBytes Sphincs.SphincsVerify.code 1089 0x211848 0xf10226ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1090 : WordOk verifyBytes Sphincs.SphincsVerify.code 1090 0x21184c 0x54002fa2 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem verify_w1091 : WordOk verifyBytes Sphincs.SphincsVerify.code 1091 0x211850 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1092 : WordOk verifyBytes Sphincs.SphincsVerify.code 1092 0x211854 0xaa1403e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1093 : WordOk verifyBytes Sphincs.SphincsVerify.code 1093 0x211858 0xaa1703e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1094 : WordOk verifyBytes Sphincs.SphincsVerify.code 1094 0x21185c 0x910c0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1095 : WordOk verifyBytes Sphincs.SphincsVerify.code 1095 0x211860 0xf929c3ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1096 : WordOk verifyBytes Sphincs.SphincsVerify.code 1096 0x211864 0xf929bfff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1097 : WordOk verifyBytes Sphincs.SphincsVerify.code 1097 0x211868 0xf929bbff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1098 : WordOk verifyBytes Sphincs.SphincsVerify.code 1098 0x21186c 0xf929b7ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1099 : WordOk verifyBytes Sphincs.SphincsVerify.code 1099 0x211870 0xf929b3ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1100 : WordOk verifyBytes Sphincs.SphincsVerify.code 1100 0x211874 0xf929afff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1101 : WordOk verifyBytes Sphincs.SphincsVerify.code 1101 0x211878 0xf929abff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1102 : WordOk verifyBytes Sphincs.SphincsVerify.code 1102 0x21187c 0xf929a7ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1103 : WordOk verifyBytes Sphincs.SphincsVerify.code 1103 0x211880 0xf929a3ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1104 : WordOk verifyBytes Sphincs.SphincsVerify.code 1104 0x211884 0xf9299fff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1105 : WordOk verifyBytes Sphincs.SphincsVerify.code 1105 0x211888 0xf9299bff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1106 : WordOk verifyBytes Sphincs.SphincsVerify.code 1106 0x21188c 0xf92997ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1107 : WordOk verifyBytes Sphincs.SphincsVerify.code 1107 0x211890 0xf92993ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1108 : WordOk verifyBytes Sphincs.SphincsVerify.code 1108 0x211894 0xf9298fff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1109 : WordOk verifyBytes Sphincs.SphincsVerify.code 1109 0x211898 0xf9298bff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1110 : WordOk verifyBytes Sphincs.SphincsVerify.code 1110 0x21189c 0xf92987ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1111 : WordOk verifyBytes Sphincs.SphincsVerify.code 1111 0x2118a0 0xf92983ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1112 : WordOk verifyBytes Sphincs.SphincsVerify.code 1112 0x2118a4 0x97fffb82 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1113 : WordOk verifyBytes Sphincs.SphincsVerify.code 1113 0x2118a8 0x914017e9 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1114 : WordOk verifyBytes Sphincs.SphincsVerify.code 1114 0x2118ac 0x914017f2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1115 : WordOk verifyBytes Sphincs.SphincsVerify.code 1115 0x2118b0 0xf96c0fe0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1116 : WordOk verifyBytes Sphincs.SphincsVerify.code 1116 0x2118b4 0x910c0129 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1117 : WordOk verifyBytes Sphincs.SphincsVerify.code 1117 0x2118b8 0x910c0252 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1118 : WordOk verifyBytes Sphincs.SphincsVerify.code 1118 0x2118bc 0x38776928 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w1119 : WordOk verifyBytes Sphincs.SphincsVerify.code 1119 0x2118c0 0x52000108 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w1120 : WordOk verifyBytes Sphincs.SphincsVerify.code 1120 0x2118c4 0x38376928 := by
  word_ok (apply Encodes.strb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w1121 : WordOk verifyBytes Sphincs.SphincsVerify.code 1121 0x2118c8 0x914017f7 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1122 : WordOk verifyBytes Sphincs.SphincsVerify.code 1122 0x2118cc 0xf96c0be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1123 : WordOk verifyBytes Sphincs.SphincsVerify.code 1123 0x2118d0 0xf96983ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1124 : WordOk verifyBytes Sphincs.SphincsVerify.code 1124 0x2118d4 0xf96987eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1125 : WordOk verifyBytes Sphincs.SphincsVerify.code 1125 0x2118d8 0xf9698bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1126 : WordOk verifyBytes Sphincs.SphincsVerify.code 1126 0x2118dc 0x39421e49 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1127 : WordOk verifyBytes Sphincs.SphincsVerify.code 1127 0x2118e0 0xf9698fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1128 : WordOk verifyBytes Sphincs.SphincsVerify.code 1128 0x2118e4 0xca0a0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1129 : WordOk verifyBytes Sphincs.SphincsVerify.code 1129 0x2118e8 0xf96c13ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1130 : WordOk verifyBytes Sphincs.SphincsVerify.code 1130 0x2118ec 0xca0b000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1131 : WordOk verifyBytes Sphincs.SphincsVerify.code 1131 0x2118f0 0xf96c17e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1132 : WordOk verifyBytes Sphincs.SphincsVerify.code 1132 0x2118f4 0xf96993ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1133 : WordOk verifyBytes Sphincs.SphincsVerify.code 1133 0x2118f8 0xf96997ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1134 : WordOk verifyBytes Sphincs.SphincsVerify.code 1134 0x2118fc 0xf92c0be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1135 : WordOk verifyBytes Sphincs.SphincsVerify.code 1135 0x211900 0xca0c0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1136 : WordOk verifyBytes Sphincs.SphincsVerify.code 1136 0x211904 0xf96c1bea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1137 : WordOk verifyBytes Sphincs.SphincsVerify.code 1137 0x211908 0xf96c1fec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1138 : WordOk verifyBytes Sphincs.SphincsVerify.code 1138 0x21190c 0x52190129 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w1139 : WordOk verifyBytes Sphincs.SphincsVerify.code 1139 0x211910 0xf92c0feb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1140 : WordOk verifyBytes Sphincs.SphincsVerify.code 1140 0x211914 0xca0d000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1141 : WordOk verifyBytes Sphincs.SphincsVerify.code 1141 0x211918 0xf9699bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1142 : WordOk verifyBytes Sphincs.SphincsVerify.code 1142 0x21191c 0xf9699ff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1143 : WordOk verifyBytes Sphincs.SphincsVerify.code 1143 0x211920 0x39021e49 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1144 : WordOk verifyBytes Sphincs.SphincsVerify.code 1144 0x211924 0xf969a3e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1145 : WordOk verifyBytes Sphincs.SphincsVerify.code 1145 0x211928 0xf96c2bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1146 : WordOk verifyBytes Sphincs.SphincsVerify.code 1146 0x21192c 0xf92c13e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1147 : WordOk verifyBytes Sphincs.SphincsVerify.code 1147 0x211930 0xca0e0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1148 : WordOk verifyBytes Sphincs.SphincsVerify.code 1148 0x211934 0xf96c23ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1149 : WordOk verifyBytes Sphincs.SphincsVerify.code 1149 0x211938 0xf92c17eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1150 : WordOk verifyBytes Sphincs.SphincsVerify.code 1150 0x21193c 0xca0f018b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1151 : WordOk verifyBytes Sphincs.SphincsVerify.code 1151 0x211940 0xf96c27ec := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 1088 to 1151. -/
theorem verify_words17 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1088 0x211844 0x97fffb9a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1089 0x211848 0xf10226ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1090 0x21184c 0x54002fa2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1091 0x211850 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1092 0x211854 0xaa1403e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1093 0x211858 0xaa1703e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1094 0x21185c 0x910c0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1095 0x211860 0xf929c3ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1096 0x211864 0xf929bfff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1097 0x211868 0xf929bbff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1098 0x21186c 0xf929b7ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1099 0x211870 0xf929b3ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1100 0x211874 0xf929afff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1101 0x211878 0xf929abff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1102 0x21187c 0xf929a7ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1103 0x211880 0xf929a3ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1104 0x211884 0xf9299fff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1105 0x211888 0xf9299bff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1106 0x21188c 0xf92997ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1107 0x211890 0xf92993ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1108 0x211894 0xf9298fff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1109 0x211898 0xf9298bff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1110 0x21189c 0xf92987ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1111 0x2118a0 0xf92983ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1112 0x2118a4 0x97fffb82 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1113 0x2118a8 0x914017e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1114 0x2118ac 0x914017f2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1115 0x2118b0 0xf96c0fe0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1116 0x2118b4 0x910c0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1117 0x2118b8 0x910c0252 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1118 0x2118bc 0x38776928 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1119 0x2118c0 0x52000108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1120 0x2118c4 0x38376928 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1121 0x2118c8 0x914017f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1122 0x2118cc 0xf96c0be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1123 0x2118d0 0xf96983ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1124 0x2118d4 0xf96987eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1125 0x2118d8 0xf9698bec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1126 0x2118dc 0x39421e49 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1127 0x2118e0 0xf9698fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1128 0x2118e4 0xca0a0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1129 0x2118e8 0xf96c13ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1130 0x2118ec 0xca0b000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1131 0x2118f0 0xf96c17e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1132 0x2118f4 0xf96993ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1133 0x2118f8 0xf96997ef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1134 0x2118fc 0xf92c0be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1135 0x211900 0xca0c0148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1136 0x211904 0xf96c1bea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1137 0x211908 0xf96c1fec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1138 0x21190c 0x52190129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1139 0x211910 0xf92c0feb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1140 0x211914 0xca0d000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1141 0x211918 0xf9699bf0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1142 0x21191c 0xf9699ff1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1143 0x211920 0x39021e49 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1144 0x211924 0xf969a3e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1145 0x211928 0xf96c2bed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1146 0x21192c 0xf92c13e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1147 0x211930 0xca0e0148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1148 0x211934 0xf96c23ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1149 0x211938 0xf92c17eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1150 0x21193c 0xca0f018b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1151 0x211940 0xf96c27ec :=
  ⟨verify_w1088, verify_w1089, verify_w1090, verify_w1091, verify_w1092, verify_w1093, verify_w1094,
    verify_w1095, verify_w1096, verify_w1097, verify_w1098, verify_w1099, verify_w1100,
    verify_w1101, verify_w1102, verify_w1103, verify_w1104, verify_w1105, verify_w1106,
    verify_w1107, verify_w1108, verify_w1109, verify_w1110, verify_w1111, verify_w1112,
    verify_w1113, verify_w1114, verify_w1115, verify_w1116, verify_w1117, verify_w1118,
    verify_w1119, verify_w1120, verify_w1121, verify_w1122, verify_w1123, verify_w1124,
    verify_w1125, verify_w1126, verify_w1127, verify_w1128, verify_w1129, verify_w1130,
    verify_w1131, verify_w1132, verify_w1133, verify_w1134, verify_w1135, verify_w1136,
    verify_w1137, verify_w1138, verify_w1139, verify_w1140, verify_w1141, verify_w1142,
    verify_w1143, verify_w1144, verify_w1145, verify_w1146, verify_w1147, verify_w1148,
    verify_w1149, verify_w1150, verify_w1151⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words17
