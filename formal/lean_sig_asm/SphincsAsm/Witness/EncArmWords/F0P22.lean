module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1408 to 1471 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1408 : WordOk verifyBytes Sphincs.SphincsVerify.code 1408 0x211d44 0x39413be9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1409 : WordOk verifyBytes Sphincs.SphincsVerify.code 1409 0x211d48 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1410 : WordOk verifyBytes Sphincs.SphincsVerify.code 1410 0x211d4c 0x54000841 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1411 : WordOk verifyBytes Sphincs.SphincsVerify.code 1411 0x211d50 0x397076a8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1412 : WordOk verifyBytes Sphincs.SphincsVerify.code 1412 0x211d54 0x39413fe9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1413 : WordOk verifyBytes Sphincs.SphincsVerify.code 1413 0x211d58 0x914017ea := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1414 : WordOk verifyBytes Sphincs.SphincsVerify.code 1414 0x211d5c 0x9120414a := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1415 : WordOk verifyBytes Sphincs.SphincsVerify.code 1415 0x211d60 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1416 : WordOk verifyBytes Sphincs.SphincsVerify.code 1416 0x211d64 0x54000781 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1417 : WordOk verifyBytes Sphincs.SphincsVerify.code 1417 0x211d68 0x39707948 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1418 : WordOk verifyBytes Sphincs.SphincsVerify.code 1418 0x211d6c 0x394143e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1419 : WordOk verifyBytes Sphincs.SphincsVerify.code 1419 0x211d70 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1420 : WordOk verifyBytes Sphincs.SphincsVerify.code 1420 0x211d74 0x54000701 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1421 : WordOk verifyBytes Sphincs.SphincsVerify.code 1421 0x211d78 0x39707d48 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1422 : WordOk verifyBytes Sphincs.SphincsVerify.code 1422 0x211d7c 0x394147e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1423 : WordOk verifyBytes Sphincs.SphincsVerify.code 1423 0x211d80 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1424 : WordOk verifyBytes Sphincs.SphincsVerify.code 1424 0x211d84 0x54000681 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1425 : WordOk verifyBytes Sphincs.SphincsVerify.code 1425 0x211d88 0x39708148 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1426 : WordOk verifyBytes Sphincs.SphincsVerify.code 1426 0x211d8c 0x39414be9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1427 : WordOk verifyBytes Sphincs.SphincsVerify.code 1427 0x211d90 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1428 : WordOk verifyBytes Sphincs.SphincsVerify.code 1428 0x211d94 0x54000601 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1429 : WordOk verifyBytes Sphincs.SphincsVerify.code 1429 0x211d98 0x39708548 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1430 : WordOk verifyBytes Sphincs.SphincsVerify.code 1430 0x211d9c 0x39414fe9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1431 : WordOk verifyBytes Sphincs.SphincsVerify.code 1431 0x211da0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1432 : WordOk verifyBytes Sphincs.SphincsVerify.code 1432 0x211da4 0x54000581 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1433 : WordOk verifyBytes Sphincs.SphincsVerify.code 1433 0x211da8 0x39708948 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1434 : WordOk verifyBytes Sphincs.SphincsVerify.code 1434 0x211dac 0x394153e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1435 : WordOk verifyBytes Sphincs.SphincsVerify.code 1435 0x211db0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1436 : WordOk verifyBytes Sphincs.SphincsVerify.code 1436 0x211db4 0x54000501 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1437 : WordOk verifyBytes Sphincs.SphincsVerify.code 1437 0x211db8 0x39708d48 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1438 : WordOk verifyBytes Sphincs.SphincsVerify.code 1438 0x211dbc 0x394157e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1439 : WordOk verifyBytes Sphincs.SphincsVerify.code 1439 0x211dc0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1440 : WordOk verifyBytes Sphincs.SphincsVerify.code 1440 0x211dc4 0x54000481 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1441 : WordOk verifyBytes Sphincs.SphincsVerify.code 1441 0x211dc8 0x39709148 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1442 : WordOk verifyBytes Sphincs.SphincsVerify.code 1442 0x211dcc 0x39415be9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1443 : WordOk verifyBytes Sphincs.SphincsVerify.code 1443 0x211dd0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1444 : WordOk verifyBytes Sphincs.SphincsVerify.code 1444 0x211dd4 0x54000401 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1445 : WordOk verifyBytes Sphincs.SphincsVerify.code 1445 0x211dd8 0x39709548 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1446 : WordOk verifyBytes Sphincs.SphincsVerify.code 1446 0x211ddc 0x39415fe9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1447 : WordOk verifyBytes Sphincs.SphincsVerify.code 1447 0x211de0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1448 : WordOk verifyBytes Sphincs.SphincsVerify.code 1448 0x211de4 0x54000381 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1449 : WordOk verifyBytes Sphincs.SphincsVerify.code 1449 0x211de8 0x39709948 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1450 : WordOk verifyBytes Sphincs.SphincsVerify.code 1450 0x211dec 0x394163e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1451 : WordOk verifyBytes Sphincs.SphincsVerify.code 1451 0x211df0 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1452 : WordOk verifyBytes Sphincs.SphincsVerify.code 1452 0x211df4 0x54000301 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1453 : WordOk verifyBytes Sphincs.SphincsVerify.code 1453 0x211df8 0x39709d48 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1454 : WordOk verifyBytes Sphincs.SphincsVerify.code 1454 0x211dfc 0x394167e9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1455 : WordOk verifyBytes Sphincs.SphincsVerify.code 1455 0x211e00 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1456 : WordOk verifyBytes Sphincs.SphincsVerify.code 1456 0x211e04 0x54000281 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1457 : WordOk verifyBytes Sphincs.SphincsVerify.code 1457 0x211e08 0x3970a148 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1458 : WordOk verifyBytes Sphincs.SphincsVerify.code 1458 0x211e0c 0x39416be9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1459 : WordOk verifyBytes Sphincs.SphincsVerify.code 1459 0x211e10 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1460 : WordOk verifyBytes Sphincs.SphincsVerify.code 1460 0x211e14 0x54000201 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1461 : WordOk verifyBytes Sphincs.SphincsVerify.code 1461 0x211e18 0x3970a548 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1462 : WordOk verifyBytes Sphincs.SphincsVerify.code 1462 0x211e1c 0x39416fe9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1463 : WordOk verifyBytes Sphincs.SphincsVerify.code 1463 0x211e20 0x6b09011f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1464 : WordOk verifyBytes Sphincs.SphincsVerify.code 1464 0x211e24 0x54000181 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1465 : WordOk verifyBytes Sphincs.SphincsVerify.code 1465 0x211e28 0x52800020 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w1466 : WordOk verifyBytes Sphincs.SphincsVerify.code 1466 0x211e2c 0x1400000b := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem verify_w1467 : WordOk verifyBytes Sphincs.SphincsVerify.code 1467 0x211e30 0xf0000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem verify_w1468 : WordOk verifyBytes Sphincs.SphincsVerify.code 1468 0x211e34 0x91184042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1469 : WordOk verifyBytes Sphincs.SphincsVerify.code 1469 0x211e38 0xaa1703e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1470 : WordOk verifyBytes Sphincs.SphincsVerify.code 1470 0x211e3c 0x94000434 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1471 : WordOk verifyBytes Sphincs.SphincsVerify.code 1471 0x211e40 0xf0000082 := by
  word_ok (apply Encodes.adrp)

/-- Words 1408 to 1471. -/
theorem verify_words22 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1408 0x211d44 0x39413be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1409 0x211d48 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1410 0x211d4c 0x54000841 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1411 0x211d50 0x397076a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1412 0x211d54 0x39413fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1413 0x211d58 0x914017ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1414 0x211d5c 0x9120414a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1415 0x211d60 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1416 0x211d64 0x54000781 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1417 0x211d68 0x39707948 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1418 0x211d6c 0x394143e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1419 0x211d70 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1420 0x211d74 0x54000701 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1421 0x211d78 0x39707d48 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1422 0x211d7c 0x394147e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1423 0x211d80 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1424 0x211d84 0x54000681 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1425 0x211d88 0x39708148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1426 0x211d8c 0x39414be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1427 0x211d90 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1428 0x211d94 0x54000601 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1429 0x211d98 0x39708548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1430 0x211d9c 0x39414fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1431 0x211da0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1432 0x211da4 0x54000581 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1433 0x211da8 0x39708948 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1434 0x211dac 0x394153e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1435 0x211db0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1436 0x211db4 0x54000501 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1437 0x211db8 0x39708d48 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1438 0x211dbc 0x394157e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1439 0x211dc0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1440 0x211dc4 0x54000481 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1441 0x211dc8 0x39709148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1442 0x211dcc 0x39415be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1443 0x211dd0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1444 0x211dd4 0x54000401 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1445 0x211dd8 0x39709548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1446 0x211ddc 0x39415fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1447 0x211de0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1448 0x211de4 0x54000381 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1449 0x211de8 0x39709948 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1450 0x211dec 0x394163e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1451 0x211df0 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1452 0x211df4 0x54000301 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1453 0x211df8 0x39709d48 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1454 0x211dfc 0x394167e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1455 0x211e00 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1456 0x211e04 0x54000281 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1457 0x211e08 0x3970a148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1458 0x211e0c 0x39416be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1459 0x211e10 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1460 0x211e14 0x54000201 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1461 0x211e18 0x3970a548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1462 0x211e1c 0x39416fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1463 0x211e20 0x6b09011f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1464 0x211e24 0x54000181 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1465 0x211e28 0x52800020 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1466 0x211e2c 0x1400000b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1467 0x211e30 0xf0000082 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1468 0x211e34 0x91184042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1469 0x211e38 0xaa1703e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1470 0x211e3c 0x94000434 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1471 0x211e40 0xf0000082 :=
  ⟨verify_w1408, verify_w1409, verify_w1410, verify_w1411, verify_w1412, verify_w1413, verify_w1414,
    verify_w1415, verify_w1416, verify_w1417, verify_w1418, verify_w1419, verify_w1420,
    verify_w1421, verify_w1422, verify_w1423, verify_w1424, verify_w1425, verify_w1426,
    verify_w1427, verify_w1428, verify_w1429, verify_w1430, verify_w1431, verify_w1432,
    verify_w1433, verify_w1434, verify_w1435, verify_w1436, verify_w1437, verify_w1438,
    verify_w1439, verify_w1440, verify_w1441, verify_w1442, verify_w1443, verify_w1444,
    verify_w1445, verify_w1446, verify_w1447, verify_w1448, verify_w1449, verify_w1450,
    verify_w1451, verify_w1452, verify_w1453, verify_w1454, verify_w1455, verify_w1456,
    verify_w1457, verify_w1458, verify_w1459, verify_w1460, verify_w1461, verify_w1462,
    verify_w1463, verify_w1464, verify_w1465, verify_w1466, verify_w1467, verify_w1468,
    verify_w1469, verify_w1470, verify_w1471⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words22
