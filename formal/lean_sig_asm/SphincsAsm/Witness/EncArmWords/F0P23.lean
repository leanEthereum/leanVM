module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 1472 to 1485 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w1472 : WordOk verifyBytes Sphincs.SphincsVerify.code 1472 0x211e44 0x9118a042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1473 : WordOk verifyBytes Sphincs.SphincsVerify.code 1473 0x211e48 0xaa1f03e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1474 : WordOk verifyBytes Sphincs.SphincsVerify.code 1474 0x211e4c 0xaa1703e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1475 : WordOk verifyBytes Sphincs.SphincsVerify.code 1475 0x211e50 0x9400042f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1476 : WordOk verifyBytes Sphincs.SphincsVerify.code 1476 0x211e54 0xaa1f03e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1477 : WordOk verifyBytes Sphincs.SphincsVerify.code 1477 0x211e58 0x91401bff := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w1478 : WordOk verifyBytes Sphincs.SphincsVerify.code 1478 0x211e5c 0x911143ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1479 : WordOk verifyBytes Sphincs.SphincsVerify.code 1479 0x211e60 0xa9454ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1480 : WordOk verifyBytes Sphincs.SphincsVerify.code 1480 0x211e64 0xa94457f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1481 : WordOk verifyBytes Sphincs.SphincsVerify.code 1481 0x211e68 0xa9435ff8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1482 : WordOk verifyBytes Sphincs.SphincsVerify.code 1482 0x211e6c 0xa94267fa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1483 : WordOk verifyBytes Sphincs.SphincsVerify.code 1483 0x211e70 0xa9416ffc := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w1484 : WordOk verifyBytes Sphincs.SphincsVerify.code 1484 0x211e74 0xa8c67bfd := by
  word_ok (apply Encodes.ldp64 (some .Post))

set_option maxRecDepth 100000 in
theorem verify_w1485 : WordOk verifyBytes Sphincs.SphincsVerify.code 1485 0x211e78 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 1472 to 1485. -/
theorem verify_words23 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 1472 0x211e44 0x9118a042 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1473 0x211e48 0xaa1f03e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1474 0x211e4c 0xaa1703e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1475 0x211e50 0x9400042f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1476 0x211e54 0xaa1f03e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1477 0x211e58 0x91401bff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1478 0x211e5c 0x911143ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1479 0x211e60 0xa9454ff4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1480 0x211e64 0xa94457f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1481 0x211e68 0xa9435ff8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1482 0x211e6c 0xa94267fa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1483 0x211e70 0xa9416ffc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1484 0x211e74 0xa8c67bfd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1485 0x211e78 0xd65f03c0 :=
  ⟨verify_w1472, verify_w1473, verify_w1474, verify_w1475, verify_w1476, verify_w1477, verify_w1478,
    verify_w1479, verify_w1480, verify_w1481, verify_w1482, verify_w1483, verify_w1484,
    verify_w1485⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words23
