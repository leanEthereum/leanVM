module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1344 to 1407 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1344 : WordOk verifyBytes Sphincs.SphincsVerify.code 1344 0x211c44 0x790022ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1345 : WordOk verifyBytes Sphincs.SphincsVerify.code 1345 0x211c48 0x94000a10 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1346 : WordOk verifyBytes Sphincs.SphincsVerify.code 1346 0x211c4c 0xf9548fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1347 : WordOk verifyBytes Sphincs.SphincsVerify.code 1347 0x211c50 0xf95493e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1348 : WordOk verifyBytes Sphincs.SphincsVerify.code 1348 0x211c54 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1349 : WordOk verifyBytes Sphincs.SphincsVerify.code 1349 0x211c58 0x794022ca := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1350 : WordOk verifyBytes Sphincs.SphincsVerify.code 1350 0x211c5c 0xb9653fe4 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1351 : WordOk verifyBytes Sphincs.SphincsVerify.code 1351 0x211c60 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1352 : WordOk verifyBytes Sphincs.SphincsVerify.code 1352 0x211c64 0xa93da7a8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1353 : WordOk verifyBytes Sphincs.SphincsVerify.code 1353 0x211c68 0xf94003e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1354 : WordOk verifyBytes Sphincs.SphincsVerify.code 1354 0x211c6c 0x52800048 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1355 : WordOk verifyBytes Sphincs.SphincsVerify.code 1355 0x211c70 0xf92c0be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1356 : WordOk verifyBytes Sphincs.SphincsVerify.code 1356 0x211c74 0x5283fa08 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1357 : WordOk verifyBytes Sphincs.SphincsVerify.code 1357 0x211c78 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1358 : WordOk verifyBytes Sphincs.SphincsVerify.code 1358 0x211c7c 0x53106529 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w1359 : WordOk verifyBytes Sphincs.SphincsVerify.code 1359 0x211c80 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1360 : WordOk verifyBytes Sphincs.SphincsVerify.code 1360 0x211c84 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1361 : WordOk verifyBytes Sphincs.SphincsVerify.code 1361 0x211c88 0xd100a3a3 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1362 : WordOk verifyBytes Sphincs.SphincsVerify.code 1362 0x211c8c 0x8b080305 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1363 : WordOk verifyBytes Sphincs.SphincsVerify.code 1363 0x211c90 0x791852aa := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1364 : WordOk verifyBytes Sphincs.SphincsVerify.code 1364 0x211c94 0xf92c0fff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1365 : WordOk verifyBytes Sphincs.SphincsVerify.code 1365 0x211c98 0xb90012a9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1366 : WordOk verifyBytes Sphincs.SphincsVerify.code 1366 0x211c9c 0x9400068f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1367 : WordOk verifyBytes Sphincs.SphincsVerify.code 1367 0x211ca0 0x394002c8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1368 : WordOk verifyBytes Sphincs.SphincsVerify.code 1368 0x211ca4 0x34000d88 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem verify_w1369 : WordOk verifyBytes Sphincs.SphincsVerify.code 1369 0x211ca8 0xf8449268 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1370 : WordOk verifyBytes Sphincs.SphincsVerify.code 1370 0x211cac 0xf8451269 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w1371 : WordOk verifyBytes Sphincs.SphincsVerify.code 1371 0x211cb0 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1372 : WordOk verifyBytes Sphincs.SphincsVerify.code 1372 0x211cb4 0x7845926a := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w1373 : WordOk verifyBytes Sphincs.SphincsVerify.code 1373 0x211cb8 0x914017e2 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1374 : WordOk verifyBytes Sphincs.SphincsVerify.code 1374 0x211cbc 0x914017e3 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1375 : WordOk verifyBytes Sphincs.SphincsVerify.code 1375 0x211cc0 0xf92983e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1376 : WordOk verifyBytes Sphincs.SphincsVerify.code 1376 0x211cc4 0x5284c088 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1377 : WordOk verifyBytes Sphincs.SphincsVerify.code 1377 0x211cc8 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1378 : WordOk verifyBytes Sphincs.SphincsVerify.code 1378 0x211ccc 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1379 : WordOk verifyBytes Sphincs.SphincsVerify.code 1379 0x211cd0 0x91204042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1380 : WordOk verifyBytes Sphincs.SphincsVerify.code 1380 0x211cd4 0x910c0063 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1381 : WordOk verifyBytes Sphincs.SphincsVerify.code 1381 0x211cd8 0x8b080284 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1382 : WordOk verifyBytes Sphincs.SphincsVerify.code 1382 0x211cdc 0x52800145 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1383 : WordOk verifyBytes Sphincs.SphincsVerify.code 1383 0x211ce0 0xf92987e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1384 : WordOk verifyBytes Sphincs.SphincsVerify.code 1384 0x211ce4 0x790022ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1385 : WordOk verifyBytes Sphincs.SphincsVerify.code 1385 0x211ce8 0x940009e8 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1386 : WordOk verifyBytes Sphincs.SphincsVerify.code 1386 0x211cec 0xf9548fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1387 : WordOk verifyBytes Sphincs.SphincsVerify.code 1387 0x211cf0 0xf95493e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1388 : WordOk verifyBytes Sphincs.SphincsVerify.code 1388 0x211cf4 0x39412bea := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1389 : WordOk verifyBytes Sphincs.SphincsVerify.code 1389 0x211cf8 0x794022cb := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1390 : WordOk verifyBytes Sphincs.SphincsVerify.code 1390 0x211cfc 0xa93da7a8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1391 : WordOk verifyBytes Sphincs.SphincsVerify.code 1391 0x211d00 0x397062a8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1392 : WordOk verifyBytes Sphincs.SphincsVerify.code 1392 0x211d04 0x791852ab := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1393 : WordOk verifyBytes Sphincs.SphincsVerify.code 1393 0x211d08 0x6b0a011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1394 : WordOk verifyBytes Sphincs.SphincsVerify.code 1394 0x211d0c 0x54000a41 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1395 : WordOk verifyBytes Sphincs.SphincsVerify.code 1395 0x211d10 0x397066a8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1396 : WordOk verifyBytes Sphincs.SphincsVerify.code 1396 0x211d14 0x39412fe9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1397 : WordOk verifyBytes Sphincs.SphincsVerify.code 1397 0x211d18 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1398 : WordOk verifyBytes Sphincs.SphincsVerify.code 1398 0x211d1c 0x540009c1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1399 : WordOk verifyBytes Sphincs.SphincsVerify.code 1399 0x211d20 0x39706aa8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1400 : WordOk verifyBytes Sphincs.SphincsVerify.code 1400 0x211d24 0x394133e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1401 : WordOk verifyBytes Sphincs.SphincsVerify.code 1401 0x211d28 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1402 : WordOk verifyBytes Sphincs.SphincsVerify.code 1402 0x211d2c 0x54000941 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1403 : WordOk verifyBytes Sphincs.SphincsVerify.code 1403 0x211d30 0x39706ea8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1404 : WordOk verifyBytes Sphincs.SphincsVerify.code 1404 0x211d34 0x394137e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1405 : WordOk verifyBytes Sphincs.SphincsVerify.code 1405 0x211d38 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1406 : WordOk verifyBytes Sphincs.SphincsVerify.code 1406 0x211d3c 0x540008c1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1407 : WordOk verifyBytes Sphincs.SphincsVerify.code 1407 0x211d40 0x397072a8 := by
  word_ok (apply Encodes.ldrb_uimm)

/-- Words 1344 to 1407. -/
theorem verify_words21 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1344 0x211c44 0x790022ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1345 0x211c48 0x94000a10 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1346 0x211c4c 0xf9548fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1347 0x211c50 0xf95493e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1348 0x211c54 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1349 0x211c58 0x794022ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1350 0x211c5c 0xb9653fe4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1351 0x211c60 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1352 0x211c64 0xa93da7a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1353 0x211c68 0xf94003e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1354 0x211c6c 0x52800048 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1355 0x211c70 0xf92c0be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1356 0x211c74 0x5283fa08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1357 0x211c78 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1358 0x211c7c 0x53106529 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1359 0x211c80 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1360 0x211c84 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1361 0x211c88 0xd100a3a3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1362 0x211c8c 0x8b080305 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1363 0x211c90 0x791852aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1364 0x211c94 0xf92c0fff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1365 0x211c98 0xb90012a9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1366 0x211c9c 0x9400068f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1367 0x211ca0 0x394002c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1368 0x211ca4 0x34000d88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1369 0x211ca8 0xf8449268 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1370 0x211cac 0xf8451269 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1371 0x211cb0 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1372 0x211cb4 0x7845926a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1373 0x211cb8 0x914017e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1374 0x211cbc 0x914017e3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1375 0x211cc0 0xf92983e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1376 0x211cc4 0x5284c088 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1377 0x211cc8 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1378 0x211ccc 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1379 0x211cd0 0x91204042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1380 0x211cd4 0x910c0063 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1381 0x211cd8 0x8b080284 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1382 0x211cdc 0x52800145 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1383 0x211ce0 0xf92987e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1384 0x211ce4 0x790022ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1385 0x211ce8 0x940009e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1386 0x211cec 0xf9548fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1387 0x211cf0 0xf95493e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1388 0x211cf4 0x39412bea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1389 0x211cf8 0x794022cb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1390 0x211cfc 0xa93da7a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1391 0x211d00 0x397062a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1392 0x211d04 0x791852ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1393 0x211d08 0x6b0a011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1394 0x211d0c 0x54000a41 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1395 0x211d10 0x397066a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1396 0x211d14 0x39412fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1397 0x211d18 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1398 0x211d1c 0x540009c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1399 0x211d20 0x39706aa8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1400 0x211d24 0x394133e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1401 0x211d28 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1402 0x211d2c 0x54000941 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1403 0x211d30 0x39706ea8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1404 0x211d34 0x394137e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1405 0x211d38 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1406 0x211d3c 0x540008c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1407 0x211d40 0x397072a8 :=
  ⟨verify_w1344, verify_w1345, verify_w1346, verify_w1347, verify_w1348, verify_w1349, verify_w1350,
    verify_w1351, verify_w1352, verify_w1353, verify_w1354, verify_w1355, verify_w1356,
    verify_w1357, verify_w1358, verify_w1359, verify_w1360, verify_w1361, verify_w1362,
    verify_w1363, verify_w1364, verify_w1365, verify_w1366, verify_w1367, verify_w1368,
    verify_w1369, verify_w1370, verify_w1371, verify_w1372, verify_w1373, verify_w1374,
    verify_w1375, verify_w1376, verify_w1377, verify_w1378, verify_w1379, verify_w1380,
    verify_w1381, verify_w1382, verify_w1383, verify_w1384, verify_w1385, verify_w1386,
    verify_w1387, verify_w1388, verify_w1389, verify_w1390, verify_w1391, verify_w1392,
    verify_w1393, verify_w1394, verify_w1395, verify_w1396, verify_w1397, verify_w1398,
    verify_w1399, verify_w1400, verify_w1401, verify_w1402, verify_w1403, verify_w1404,
    verify_w1405, verify_w1406, verify_w1407⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words21
