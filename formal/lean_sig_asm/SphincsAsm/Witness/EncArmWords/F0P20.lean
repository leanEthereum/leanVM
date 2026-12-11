module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1280 to 1343 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1280 : WordOk verifyBytes Sphincs.SphincsVerify.code 1280 0x211b44 0xd100a3a3 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1281 : WordOk verifyBytes Sphincs.SphincsVerify.code 1281 0x211b48 0x8b080305 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1282 : WordOk verifyBytes Sphincs.SphincsVerify.code 1282 0x211b4c 0xf92c0bff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1283 : WordOk verifyBytes Sphincs.SphincsVerify.code 1283 0x211b50 0xf92c0fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1284 : WordOk verifyBytes Sphincs.SphincsVerify.code 1284 0x211b54 0x940006e1 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1285 : WordOk verifyBytes Sphincs.SphincsVerify.code 1285 0x211b58 0x394002c8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1286 : WordOk verifyBytes Sphincs.SphincsVerify.code 1286 0x211b5c 0x340017c8 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem verify_w1287 : WordOk verifyBytes Sphincs.SphincsVerify.code 1287 0x211b60 0xf8449268 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1288 : WordOk verifyBytes Sphincs.SphincsVerify.code 1288 0x211b64 0xf8451269 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1289 : WordOk verifyBytes Sphincs.SphincsVerify.code 1289 0x211b68 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1290 : WordOk verifyBytes Sphincs.SphincsVerify.code 1290 0x211b6c 0x7845926a := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w1291 : WordOk verifyBytes Sphincs.SphincsVerify.code 1291 0x211b70 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1292 : WordOk verifyBytes Sphincs.SphincsVerify.code 1292 0x211b74 0x914017e3 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1293 : WordOk verifyBytes Sphincs.SphincsVerify.code 1293 0x211b78 0xf92983e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1294 : WordOk verifyBytes Sphincs.SphincsVerify.code 1294 0x211b7c 0x52849c88 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1295 : WordOk verifyBytes Sphincs.SphincsVerify.code 1295 0x211b80 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1296 : WordOk verifyBytes Sphincs.SphincsVerify.code 1296 0x211b84 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1297 : WordOk verifyBytes Sphincs.SphincsVerify.code 1297 0x211b88 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1298 : WordOk verifyBytes Sphincs.SphincsVerify.code 1298 0x211b8c 0x910c0063 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1299 : WordOk verifyBytes Sphincs.SphincsVerify.code 1299 0x211b90 0x8b080304 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1300 : WordOk verifyBytes Sphincs.SphincsVerify.code 1300 0x211b94 0x52800105 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1301 : WordOk verifyBytes Sphincs.SphincsVerify.code 1301 0x211b98 0xf92987e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1302 : WordOk verifyBytes Sphincs.SphincsVerify.code 1302 0x211b9c 0x790022ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1303 : WordOk verifyBytes Sphincs.SphincsVerify.code 1303 0x211ba0 0x94000a3a := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1304 : WordOk verifyBytes Sphincs.SphincsVerify.code 1304 0x211ba4 0xf9548fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1305 : WordOk verifyBytes Sphincs.SphincsVerify.code 1305 0x211ba8 0xf95493e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1306 : WordOk verifyBytes Sphincs.SphincsVerify.code 1306 0x211bac 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1307 : WordOk verifyBytes Sphincs.SphincsVerify.code 1307 0x211bb0 0xf94007eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1308 : WordOk verifyBytes Sphincs.SphincsVerify.code 1308 0x211bb4 0x794022ca := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1309 : WordOk verifyBytes Sphincs.SphincsVerify.code 1309 0x211bb8 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1310 : WordOk verifyBytes Sphincs.SphincsVerify.code 1310 0x211bbc 0xa93da7a8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1311 : WordOk verifyBytes Sphincs.SphincsVerify.code 1311 0x211bc0 0xb9602be4 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1312 : WordOk verifyBytes Sphincs.SphincsVerify.code 1312 0x211bc4 0x52800029 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1313 : WordOk verifyBytes Sphincs.SphincsVerify.code 1313 0x211bc8 0xd350fd68 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w1314 : WordOk verifyBytes Sphincs.SphincsVerify.code 1314 0x211bcc 0x791852aa := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1315 : WordOk verifyBytes Sphincs.SphincsVerify.code 1315 0x211bd0 0x53083d6a := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w1316 : WordOk verifyBytes Sphincs.SphincsVerify.code 1316 0x211bd4 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1317 : WordOk verifyBytes Sphincs.SphincsVerify.code 1317 0x211bd8 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1318 : WordOk verifyBytes Sphincs.SphincsVerify.code 1318 0x211bdc 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1319 : WordOk verifyBytes Sphincs.SphincsVerify.code 1319 0x211be0 0xf92c0fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1320 : WordOk verifyBytes Sphincs.SphincsVerify.code 1320 0x211be4 0x52835788 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1321 : WordOk verifyBytes Sphincs.SphincsVerify.code 1321 0x211be8 0xd100a3a3 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1322 : WordOk verifyBytes Sphincs.SphincsVerify.code 1322 0x211bec 0x8b080305 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1323 : WordOk verifyBytes Sphincs.SphincsVerify.code 1323 0x211bf0 0xf92c0be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1324 : WordOk verifyBytes Sphincs.SphincsVerify.code 1324 0x211bf4 0xb90012aa := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1325 : WordOk verifyBytes Sphincs.SphincsVerify.code 1325 0x211bf8 0x940006b8 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1326 : WordOk verifyBytes Sphincs.SphincsVerify.code 1326 0x211bfc 0x394002c8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1327 : WordOk verifyBytes Sphincs.SphincsVerify.code 1327 0x211c00 0x340012a8 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem verify_w1328 : WordOk verifyBytes Sphincs.SphincsVerify.code 1328 0x211c04 0xf8449268 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1329 : WordOk verifyBytes Sphincs.SphincsVerify.code 1329 0x211c08 0xf8451269 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1330 : WordOk verifyBytes Sphincs.SphincsVerify.code 1330 0x211c0c 0x910173f4 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1331 : WordOk verifyBytes Sphincs.SphincsVerify.code 1331 0x211c10 0x7845926a := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w1332 : WordOk verifyBytes Sphincs.SphincsVerify.code 1332 0x211c14 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1333 : WordOk verifyBytes Sphincs.SphincsVerify.code 1333 0x211c18 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1334 : WordOk verifyBytes Sphincs.SphincsVerify.code 1334 0x211c1c 0xf92983e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1335 : WordOk verifyBytes Sphincs.SphincsVerify.code 1335 0x211c20 0x5284ae88 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1336 : WordOk verifyBytes Sphincs.SphincsVerify.code 1336 0x211c24 0x914017e3 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1337 : WordOk verifyBytes Sphincs.SphincsVerify.code 1337 0x211c28 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1338 : WordOk verifyBytes Sphincs.SphincsVerify.code 1338 0x211c2c 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1339 : WordOk verifyBytes Sphincs.SphincsVerify.code 1339 0x211c30 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1340 : WordOk verifyBytes Sphincs.SphincsVerify.code 1340 0x211c34 0x910c0063 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1341 : WordOk verifyBytes Sphincs.SphincsVerify.code 1341 0x211c38 0x8b080284 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1342 : WordOk verifyBytes Sphincs.SphincsVerify.code 1342 0x211c3c 0x52800105 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1343 : WordOk verifyBytes Sphincs.SphincsVerify.code 1343 0x211c40 0xf92987e9 := by
  word_ok (apply Encodes.str64_uimm)

/-- Words 1280 to 1343. -/
theorem verify_words20 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1280 0x211b44 0xd100a3a3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1281 0x211b48 0x8b080305 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1282 0x211b4c 0xf92c0bff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1283 0x211b50 0xf92c0fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1284 0x211b54 0x940006e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1285 0x211b58 0x394002c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1286 0x211b5c 0x340017c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1287 0x211b60 0xf8449268 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1288 0x211b64 0xf8451269 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1289 0x211b68 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1290 0x211b6c 0x7845926a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1291 0x211b70 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1292 0x211b74 0x914017e3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1293 0x211b78 0xf92983e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1294 0x211b7c 0x52849c88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1295 0x211b80 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1296 0x211b84 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1297 0x211b88 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1298 0x211b8c 0x910c0063 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1299 0x211b90 0x8b080304 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1300 0x211b94 0x52800105 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1301 0x211b98 0xf92987e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1302 0x211b9c 0x790022ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1303 0x211ba0 0x94000a3a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1304 0x211ba4 0xf9548fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1305 0x211ba8 0xf95493e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1306 0x211bac 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1307 0x211bb0 0xf94007eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1308 0x211bb4 0x794022ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1309 0x211bb8 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1310 0x211bbc 0xa93da7a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1311 0x211bc0 0xb9602be4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1312 0x211bc4 0x52800029 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1313 0x211bc8 0xd350fd68 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1314 0x211bcc 0x791852aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1315 0x211bd0 0x53083d6a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1316 0x211bd4 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1317 0x211bd8 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1318 0x211bdc 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1319 0x211be0 0xf92c0fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1320 0x211be4 0x52835788 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1321 0x211be8 0xd100a3a3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1322 0x211bec 0x8b080305 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1323 0x211bf0 0xf92c0be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1324 0x211bf4 0xb90012aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1325 0x211bf8 0x940006b8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1326 0x211bfc 0x394002c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1327 0x211c00 0x340012a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1328 0x211c04 0xf8449268 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1329 0x211c08 0xf8451269 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1330 0x211c0c 0x910173f4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1331 0x211c10 0x7845926a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1332 0x211c14 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1333 0x211c18 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1334 0x211c1c 0xf92983e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1335 0x211c20 0x5284ae88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1336 0x211c24 0x914017e3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1337 0x211c28 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1338 0x211c2c 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1339 0x211c30 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1340 0x211c34 0x910c0063 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1341 0x211c38 0x8b080284 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1342 0x211c3c 0x52800105 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1343 0x211c40 0xf92987e9 :=
  ⟨verify_w1280, verify_w1281, verify_w1282, verify_w1283, verify_w1284, verify_w1285, verify_w1286,
    verify_w1287, verify_w1288, verify_w1289, verify_w1290, verify_w1291, verify_w1292,
    verify_w1293, verify_w1294, verify_w1295, verify_w1296, verify_w1297, verify_w1298,
    verify_w1299, verify_w1300, verify_w1301, verify_w1302, verify_w1303, verify_w1304,
    verify_w1305, verify_w1306, verify_w1307, verify_w1308, verify_w1309, verify_w1310,
    verify_w1311, verify_w1312, verify_w1313, verify_w1314, verify_w1315, verify_w1316,
    verify_w1317, verify_w1318, verify_w1319, verify_w1320, verify_w1321, verify_w1322,
    verify_w1323, verify_w1324, verify_w1325, verify_w1326, verify_w1327, verify_w1328,
    verify_w1329, verify_w1330, verify_w1331, verify_w1332, verify_w1333, verify_w1334,
    verify_w1335, verify_w1336, verify_w1337, verify_w1338, verify_w1339, verify_w1340,
    verify_w1341, verify_w1342, verify_w1343⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words20
