module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1216 to 1279 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1216 : WordOk verifyBytes Sphincs.SphincsVerify.code 1216 0x211a44 0x9b082788 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem verify_w1217 : WordOk verifyBytes Sphincs.SphincsVerify.code 1217 0x211a48 0x794a41ab := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1218 : WordOk verifyBytes Sphincs.SphincsVerify.code 1218 0x211a4c 0xf961ebe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1219 : WordOk verifyBytes Sphincs.SphincsVerify.code 1219 0x211a50 0x91400bf6 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1220 : WordOk verifyBytes Sphincs.SphincsVerify.code 1220 0x211a54 0x9100079c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1221 : WordOk verifyBytes Sphincs.SphincsVerify.code 1221 0x211a58 0x912462d6 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1222 : WordOk verifyBytes Sphincs.SphincsVerify.code 1222 0x211a5c 0x914017f5 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1223 : WordOk verifyBytes Sphincs.SphincsVerify.code 1223 0x211a60 0xf94013f8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1224 : WordOk verifyBytes Sphincs.SphincsVerify.code 1224 0x211a64 0xf9148fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1225 : WordOk verifyBytes Sphincs.SphincsVerify.code 1225 0x211a68 0xf100739f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1226 : WordOk verifyBytes Sphincs.SphincsVerify.code 1226 0x211a6c 0x912042b5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1227 : WordOk verifyBytes Sphincs.SphincsVerify.code 1227 0x211a70 0xf91493ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1228 : WordOk verifyBytes Sphincs.SphincsVerify.code 1228 0x211a74 0xa9002909 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1229 : WordOk verifyBytes Sphincs.SphincsVerify.code 1229 0x211a78 0x528018c9 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1230 : WordOk verifyBytes Sphincs.SphincsVerify.code 1230 0x211a7c 0x910173ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1231 : WordOk verifyBytes Sphincs.SphincsVerify.code 1231 0x211a80 0x7900210b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1232 : WordOk verifyBytes Sphincs.SphincsVerify.code 1232 0x211a84 0xf9401be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1233 : WordOk verifyBytes Sphincs.SphincsVerify.code 1233 0x211a88 0x790022cb := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1234 : WordOk verifyBytes Sphincs.SphincsVerify.code 1234 0x211a8c 0x5280006b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1235 : WordOk verifyBytes Sphincs.SphincsVerify.code 1235 0x211a90 0x54ffbec1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1236 : WordOk verifyBytes Sphincs.SphincsVerify.code 1236 0x211a94 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1237 : WordOk verifyBytes Sphincs.SphincsVerify.code 1237 0x211a98 0xf80012a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w1238 : WordOk verifyBytes Sphincs.SphincsVerify.code 1238 0x211a9c 0x52800088 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1239 : WordOk verifyBytes Sphincs.SphincsVerify.code 1239 0x211aa0 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1240 : WordOk verifyBytes Sphincs.SphincsVerify.code 1240 0x211aa4 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1241 : WordOk verifyBytes Sphincs.SphincsVerify.code 1241 0x211aa8 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1242 : WordOk verifyBytes Sphincs.SphincsVerify.code 1242 0x211aac 0x91400bf3 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1243 : WordOk verifyBytes Sphincs.SphincsVerify.code 1243 0x211ab0 0x390002bf := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1244 : WordOk verifyBytes Sphincs.SphincsVerify.code 1244 0x211ab4 0x390026a8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1245 : WordOk verifyBytes Sphincs.SphincsVerify.code 1245 0x211ab8 0x91246273 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1246 : WordOk verifyBytes Sphincs.SphincsVerify.code 1246 0x211abc 0xb800a2ba := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w1247 : WordOk verifyBytes Sphincs.SphincsVerify.code 1247 0x211ac0 0xf800e2bf := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w1248 : WordOk verifyBytes Sphincs.SphincsVerify.code 1248 0x211ac4 0x97fffb0d := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1249 : WordOk verifyBytes Sphincs.SphincsVerify.code 1249 0x211ac8 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1250 : WordOk verifyBytes Sphincs.SphincsVerify.code 1250 0x211acc 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1251 : WordOk verifyBytes Sphincs.SphincsVerify.code 1251 0x211ad0 0x52800242 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1252 : WordOk verifyBytes Sphincs.SphincsVerify.code 1252 0x211ad4 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1253 : WordOk verifyBytes Sphincs.SphincsVerify.code 1253 0x211ad8 0x94000641 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1254 : WordOk verifyBytes Sphincs.SphincsVerify.code 1254 0x211adc 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1255 : WordOk verifyBytes Sphincs.SphincsVerify.code 1255 0x211ae0 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1256 : WordOk verifyBytes Sphincs.SphincsVerify.code 1256 0x211ae4 0x528002c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1257 : WordOk verifyBytes Sphincs.SphincsVerify.code 1257 0x211ae8 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1258 : WordOk verifyBytes Sphincs.SphincsVerify.code 1258 0x211aec 0x91204021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1259 : WordOk verifyBytes Sphincs.SphincsVerify.code 1259 0x211af0 0x9400063b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1260 : WordOk verifyBytes Sphincs.SphincsVerify.code 1260 0x211af4 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1261 : WordOk verifyBytes Sphincs.SphincsVerify.code 1261 0x211af8 0x91401be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1262 : WordOk verifyBytes Sphincs.SphincsVerify.code 1262 0x211afc 0x52803f02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1263 : WordOk verifyBytes Sphincs.SphincsVerify.code 1263 0x211b00 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1264 : WordOk verifyBytes Sphincs.SphincsVerify.code 1264 0x211b04 0x9108c021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1265 : WordOk verifyBytes Sphincs.SphincsVerify.code 1265 0x211b08 0x94000635 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1266 : WordOk verifyBytes Sphincs.SphincsVerify.code 1266 0x211b0c 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1267 : WordOk verifyBytes Sphincs.SphincsVerify.code 1267 0x211b10 0xd100a3a0 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1268 : WordOk verifyBytes Sphincs.SphincsVerify.code 1268 0x211b14 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1269 : WordOk verifyBytes Sphincs.SphincsVerify.code 1269 0x211b18 0x9400068b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1270 : WordOk verifyBytes Sphincs.SphincsVerify.code 1270 0x211b1c 0xa94123e9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1271 : WordOk verifyBytes Sphincs.SphincsVerify.code 1271 0x211b20 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1272 : WordOk verifyBytes Sphincs.SphincsVerify.code 1272 0x211b24 0xb95b17e4 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1273 : WordOk verifyBytes Sphincs.SphincsVerify.code 1273 0x211b28 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1274 : WordOk verifyBytes Sphincs.SphincsVerify.code 1274 0x211b2c 0x910173f8 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1275 : WordOk verifyBytes Sphincs.SphincsVerify.code 1275 0x211b30 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1276 : WordOk verifyBytes Sphincs.SphincsVerify.code 1276 0x211b34 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1277 : WordOk verifyBytes Sphincs.SphincsVerify.code 1277 0x211b38 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1278 : WordOk verifyBytes Sphincs.SphincsVerify.code 1278 0x211b3c 0xb90012a8 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1279 : WordOk verifyBytes Sphincs.SphincsVerify.code 1279 0x211b40 0x5282b508 := by
  word_ok (apply Encodes.movz .LSL0)

/-- Words 1216 to 1279. -/
theorem verify_words19 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1216 0x211a44 0x9b082788 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1217 0x211a48 0x794a41ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1218 0x211a4c 0xf961ebe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1219 0x211a50 0x91400bf6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1220 0x211a54 0x9100079c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1221 0x211a58 0x912462d6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1222 0x211a5c 0x914017f5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1223 0x211a60 0xf94013f8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1224 0x211a64 0xf9148fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1225 0x211a68 0xf100739f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1226 0x211a6c 0x912042b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1227 0x211a70 0xf91493ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1228 0x211a74 0xa9002909 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1229 0x211a78 0x528018c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1230 0x211a7c 0x910173ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1231 0x211a80 0x7900210b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1232 0x211a84 0xf9401be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1233 0x211a88 0x790022cb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1234 0x211a8c 0x5280006b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1235 0x211a90 0x54ffbec1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1236 0x211a94 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1237 0x211a98 0xf80012a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1238 0x211a9c 0x52800088 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1239 0x211aa0 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1240 0x211aa4 0x2a1f03e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1241 0x211aa8 0x52802b02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1242 0x211aac 0x91400bf3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1243 0x211ab0 0x390002bf ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1244 0x211ab4 0x390026a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1245 0x211ab8 0x91246273 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1246 0x211abc 0xb800a2ba ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1247 0x211ac0 0xf800e2bf ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1248 0x211ac4 0x97fffb0d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1249 0x211ac8 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1250 0x211acc 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1251 0x211ad0 0x52800242 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1252 0x211ad4 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1253 0x211ad8 0x94000641 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1254 0x211adc 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1255 0x211ae0 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1256 0x211ae4 0x528002c2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1257 0x211ae8 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1258 0x211aec 0x91204021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1259 0x211af0 0x9400063b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1260 0x211af4 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1261 0x211af8 0x91401be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1262 0x211afc 0x52803f02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1263 0x211b00 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1264 0x211b04 0x9108c021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1265 0x211b08 0x94000635 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1266 0x211b0c 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1267 0x211b10 0xd100a3a0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1268 0x211b14 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1269 0x211b18 0x9400068b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1270 0x211b1c 0xa94123e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1271 0x211b20 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1272 0x211b24 0xb95b17e4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1273 0x211b28 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1274 0x211b2c 0x910173f8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1275 0x211b30 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1276 0x211b34 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1277 0x211b38 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1278 0x211b3c 0xb90012a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1279 0x211b40 0x5282b508 :=
  ⟨verify_w1216, verify_w1217, verify_w1218, verify_w1219, verify_w1220, verify_w1221, verify_w1222,
    verify_w1223, verify_w1224, verify_w1225, verify_w1226, verify_w1227, verify_w1228,
    verify_w1229, verify_w1230, verify_w1231, verify_w1232, verify_w1233, verify_w1234,
    verify_w1235, verify_w1236, verify_w1237, verify_w1238, verify_w1239, verify_w1240,
    verify_w1241, verify_w1242, verify_w1243, verify_w1244, verify_w1245, verify_w1246,
    verify_w1247, verify_w1248, verify_w1249, verify_w1250, verify_w1251, verify_w1252,
    verify_w1253, verify_w1254, verify_w1255, verify_w1256, verify_w1257, verify_w1258,
    verify_w1259, verify_w1260, verify_w1261, verify_w1262, verify_w1263, verify_w1264,
    verify_w1265, verify_w1266, verify_w1267, verify_w1268, verify_w1269, verify_w1270,
    verify_w1271, verify_w1272, verify_w1273, verify_w1274, verify_w1275, verify_w1276,
    verify_w1277, verify_w1278, verify_w1279⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words19
