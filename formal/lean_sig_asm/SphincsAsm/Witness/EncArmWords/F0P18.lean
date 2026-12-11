module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1152 to 1215 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1152 : WordOk verifyBytes Sphincs.SphincsVerify.code 1152 0x211944 0xf969afee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1153 : WordOk verifyBytes Sphincs.SphincsVerify.code 1153 0x211948 0xf92c1feb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1154 : WordOk verifyBytes Sphincs.SphincsVerify.code 1154 0x21194c 0xf96c37eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1155 : WordOk verifyBytes Sphincs.SphincsVerify.code 1155 0x211950 0xf92c1be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1156 : WordOk verifyBytes Sphincs.SphincsVerify.code 1156 0x211954 0xca100148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1157 : WordOk verifyBytes Sphincs.SphincsVerify.code 1157 0x211958 0xca11018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1158 : WordOk verifyBytes Sphincs.SphincsVerify.code 1158 0x21195c 0xca0901a9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1159 : WordOk verifyBytes Sphincs.SphincsVerify.code 1159 0x211960 0xf969a7f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1160 : WordOk verifyBytes Sphincs.SphincsVerify.code 1160 0x211964 0xf969abe1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1161 : WordOk verifyBytes Sphincs.SphincsVerify.code 1161 0x211968 0xf96c2fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1162 : WordOk verifyBytes Sphincs.SphincsVerify.code 1162 0x21196c 0xf96c33ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1163 : WordOk verifyBytes Sphincs.SphincsVerify.code 1163 0x211970 0xf92c23e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1164 : WordOk verifyBytes Sphincs.SphincsVerify.code 1164 0x211974 0xf969b3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1165 : WordOk verifyBytes Sphincs.SphincsVerify.code 1165 0x211978 0xf92c27ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1166 : WordOk verifyBytes Sphincs.SphincsVerify.code 1166 0x21197c 0xf96c3bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1167 : WordOk verifyBytes Sphincs.SphincsVerify.code 1167 0x211980 0xca0e016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1168 : WordOk verifyBytes Sphincs.SphincsVerify.code 1168 0x211984 0xf969b7ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1169 : WordOk verifyBytes Sphincs.SphincsVerify.code 1169 0x211988 0xf92c2be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1170 : WordOk verifyBytes Sphincs.SphincsVerify.code 1170 0x21198c 0xf96c3fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1171 : WordOk verifyBytes Sphincs.SphincsVerify.code 1171 0x211990 0xca12014a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1172 : WordOk verifyBytes Sphincs.SphincsVerify.code 1172 0x211994 0xca0101ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1173 : WordOk verifyBytes Sphincs.SphincsVerify.code 1173 0x211998 0xca080188 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1174 : WordOk verifyBytes Sphincs.SphincsVerify.code 1174 0x21199c 0xf92c2fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1175 : WordOk verifyBytes Sphincs.SphincsVerify.code 1175 0x2119a0 0xf969bbea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1176 : WordOk verifyBytes Sphincs.SphincsVerify.code 1176 0x2119a4 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1177 : WordOk verifyBytes Sphincs.SphincsVerify.code 1177 0x2119a8 0xf92c33ed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1178 : WordOk verifyBytes Sphincs.SphincsVerify.code 1178 0x2119ac 0xf96c43ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1179 : WordOk verifyBytes Sphincs.SphincsVerify.code 1179 0x2119b0 0xf969bfed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1180 : WordOk verifyBytes Sphincs.SphincsVerify.code 1180 0x2119b4 0xf92c37eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1181 : WordOk verifyBytes Sphincs.SphincsVerify.code 1181 0x2119b8 0xf96c47eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1182 : WordOk verifyBytes Sphincs.SphincsVerify.code 1182 0x2119bc 0xf92c3be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1183 : WordOk verifyBytes Sphincs.SphincsVerify.code 1183 0x2119c0 0xf969c3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1184 : WordOk verifyBytes Sphincs.SphincsVerify.code 1184 0x2119c4 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1185 : WordOk verifyBytes Sphincs.SphincsVerify.code 1185 0x2119c8 0xf92c3fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1186 : WordOk verifyBytes Sphincs.SphincsVerify.code 1186 0x2119cc 0xf96c4be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1187 : WordOk verifyBytes Sphincs.SphincsVerify.code 1187 0x2119d0 0xca0a018a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1188 : WordOk verifyBytes Sphincs.SphincsVerify.code 1188 0x2119d4 0xca0d016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1189 : WordOk verifyBytes Sphincs.SphincsVerify.code 1189 0x2119d8 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1190 : WordOk verifyBytes Sphincs.SphincsVerify.code 1190 0x2119dc 0x910c02f7 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1191 : WordOk verifyBytes Sphincs.SphincsVerify.code 1191 0x2119e0 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1192 : WordOk verifyBytes Sphincs.SphincsVerify.code 1192 0x2119e4 0xf92c43ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1193 : WordOk verifyBytes Sphincs.SphincsVerify.code 1193 0x2119e8 0xf92c47eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1194 : WordOk verifyBytes Sphincs.SphincsVerify.code 1194 0x2119ec 0xf92c4be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1195 : WordOk verifyBytes Sphincs.SphincsVerify.code 1195 0x2119f0 0x9400055c := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1196 : WordOk verifyBytes Sphincs.SphincsVerify.code 1196 0x2119f4 0xf96c13e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1197 : WordOk verifyBytes Sphincs.SphincsVerify.code 1197 0x2119f8 0xf96c0fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1198 : WordOk verifyBytes Sphincs.SphincsVerify.code 1198 0x2119fc 0x91000718 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1199 : WordOk verifyBytes Sphincs.SphincsVerify.code 1199 0x211a00 0xf96c0bea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1200 : WordOk verifyBytes Sphincs.SphincsVerify.code 1200 0x211a04 0x91400fed := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1201 : WordOk verifyBytes Sphincs.SphincsVerify.code 1201 0x211a08 0xf1002b1f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1202 : WordOk verifyBytes Sphincs.SphincsVerify.code 1202 0x211a0c 0x913b01ad := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1203 : WordOk verifyBytes Sphincs.SphincsVerify.code 1203 0x211a10 0x2a1c03fa := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1204 : WordOk verifyBytes Sphincs.SphincsVerify.code 1204 0x211a14 0xaa1b03fc := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1205 : WordOk verifyBytes Sphincs.SphincsVerify.code 1205 0x211a18 0xf9298be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1206 : WordOk verifyBytes Sphincs.SphincsVerify.code 1206 0x211a1c 0xf92987e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1207 : WordOk verifyBytes Sphincs.SphincsVerify.code 1207 0x211a20 0xf92983ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1208 : WordOk verifyBytes Sphincs.SphincsVerify.code 1208 0x211a24 0xf921ebea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1209 : WordOk verifyBytes Sphincs.SphincsVerify.code 1209 0x211a28 0xf921efe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1210 : WordOk verifyBytes Sphincs.SphincsVerify.code 1210 0x211a2c 0x790a41a8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1211 : WordOk verifyBytes Sphincs.SphincsVerify.code 1211 0x211a30 0x54ffc6c1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1212 : WordOk verifyBytes Sphincs.SphincsVerify.code 1212 0x211a34 0x52800248 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1213 : WordOk verifyBytes Sphincs.SphincsVerify.code 1213 0x211a38 0x91401be9 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1214 : WordOk verifyBytes Sphincs.SphincsVerify.code 1214 0x211a3c 0xf961efea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1215 : WordOk verifyBytes Sphincs.SphincsVerify.code 1215 0x211a40 0x9108c129 := by
  word_ok (apply Encodes.add_imm .S0)

/-- Words 1152 to 1215. -/
theorem verify_words18 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1152 0x211944 0xf969afee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1153 0x211948 0xf92c1feb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1154 0x21194c 0xf96c37eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1155 0x211950 0xf92c1be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1156 0x211954 0xca100148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1157 0x211958 0xca11018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1158 0x21195c 0xca0901a9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1159 0x211960 0xf969a7f2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1160 0x211964 0xf969abe1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1161 0x211968 0xf96c2fea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1162 0x21196c 0xf96c33ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1163 0x211970 0xf92c23e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1164 0x211974 0xf969b3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1165 0x211978 0xf92c27ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1166 0x21197c 0xf96c3bec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1167 0x211980 0xca0e016b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1168 0x211984 0xf969b7ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1169 0x211988 0xf92c2be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1170 0x21198c 0xf96c3fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1171 0x211990 0xca12014a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1172 0x211994 0xca0101ad ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1173 0x211998 0xca080188 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1174 0x21199c 0xf92c2fea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1175 0x2119a0 0xf969bbea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1176 0x2119a4 0xca0e0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1177 0x2119a8 0xf92c33ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1178 0x2119ac 0xf96c43ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1179 0x2119b0 0xf969bfed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1180 0x2119b4 0xf92c37eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1181 0x2119b8 0xf96c47eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1182 0x2119bc 0xf92c3be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1183 0x2119c0 0xf969c3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1184 0x2119c4 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1185 0x2119c8 0xf92c3fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1186 0x2119cc 0xf96c4be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1187 0x2119d0 0xca0a018a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1188 0x2119d4 0xca0d016b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1189 0x2119d8 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1190 0x2119dc 0x910c02f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1191 0x2119e0 0xca080128 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1192 0x2119e4 0xf92c43ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1193 0x2119e8 0xf92c47eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1194 0x2119ec 0xf92c4be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1195 0x2119f0 0x9400055c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1196 0x2119f4 0xf96c13e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1197 0x2119f8 0xf96c0fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1198 0x2119fc 0x91000718 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1199 0x211a00 0xf96c0bea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1200 0x211a04 0x91400fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1201 0x211a08 0xf1002b1f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1202 0x211a0c 0x913b01ad ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1203 0x211a10 0x2a1c03fa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1204 0x211a14 0xaa1b03fc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1205 0x211a18 0xf9298be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1206 0x211a1c 0xf92987e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1207 0x211a20 0xf92983ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1208 0x211a24 0xf921ebea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1209 0x211a28 0xf921efe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1210 0x211a2c 0x790a41a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1211 0x211a30 0x54ffc6c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1212 0x211a34 0x52800248 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1213 0x211a38 0x91401be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1214 0x211a3c 0xf961efea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1215 0x211a40 0x9108c129 :=
  ⟨verify_w1152, verify_w1153, verify_w1154, verify_w1155, verify_w1156, verify_w1157, verify_w1158,
    verify_w1159, verify_w1160, verify_w1161, verify_w1162, verify_w1163, verify_w1164,
    verify_w1165, verify_w1166, verify_w1167, verify_w1168, verify_w1169, verify_w1170,
    verify_w1171, verify_w1172, verify_w1173, verify_w1174, verify_w1175, verify_w1176,
    verify_w1177, verify_w1178, verify_w1179, verify_w1180, verify_w1181, verify_w1182,
    verify_w1183, verify_w1184, verify_w1185, verify_w1186, verify_w1187, verify_w1188,
    verify_w1189, verify_w1190, verify_w1191, verify_w1192, verify_w1193, verify_w1194,
    verify_w1195, verify_w1196, verify_w1197, verify_w1198, verify_w1199, verify_w1200,
    verify_w1201, verify_w1202, verify_w1203, verify_w1204, verify_w1205, verify_w1206,
    verify_w1207, verify_w1208, verify_w1209, verify_w1210, verify_w1211, verify_w1212,
    verify_w1213, verify_w1214, verify_w1215⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words18
