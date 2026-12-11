module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 448 to 511 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w448 : WordOk verifyBytes Sphincs.SphincsVerify.code 448 0x210e44 0xf9535e88 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w449 : WordOk verifyBytes Sphincs.SphincsVerify.code 449 0x210e48 0x7903a76a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w450 : WordOk verifyBytes Sphincs.SphincsVerify.code 450 0x210e4c 0xa9002568 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w451 : WordOk verifyBytes Sphincs.SphincsVerify.code 451 0x210e50 0xb9402be8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w452 : WordOk verifyBytes Sphincs.SphincsVerify.code 452 0x210e54 0xb94023e9 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w453 : WordOk verifyBytes Sphincs.SphincsVerify.code 453 0x210e58 0x5ac00916 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w454 : WordOk verifyBytes Sphincs.SphincsVerify.code 454 0x210e5c 0xb9401be8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w455 : WordOk verifyBytes Sphincs.SphincsVerify.code 455 0x210e60 0x5ac0093a := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w456 : WordOk verifyBytes Sphincs.SphincsVerify.code 456 0x210e64 0x5ac00913 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w457 : WordOk verifyBytes Sphincs.SphincsVerify.code 457 0x210e68 0x97fffe11 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w458 : WordOk verifyBytes Sphincs.SphincsVerify.code 458 0x210e6c 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w459 : WordOk verifyBytes Sphincs.SphincsVerify.code 459 0x210e70 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w460 : WordOk verifyBytes Sphincs.SphincsVerify.code 460 0x210e74 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w461 : WordOk verifyBytes Sphincs.SphincsVerify.code 461 0x210e78 0x9137c000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w462 : WordOk verifyBytes Sphincs.SphincsVerify.code 462 0x210e7c 0x910c0021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w463 : WordOk verifyBytes Sphincs.SphincsVerify.code 463 0x210e80 0x97fffe0b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w464 : WordOk verifyBytes Sphincs.SphincsVerify.code 464 0x210e84 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w465 : WordOk verifyBytes Sphincs.SphincsVerify.code 465 0x210e88 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w466 : WordOk verifyBytes Sphincs.SphincsVerify.code 466 0x210e8c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w467 : WordOk verifyBytes Sphincs.SphincsVerify.code 467 0x210e90 0x91238000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w468 : WordOk verifyBytes Sphincs.SphincsVerify.code 468 0x210e94 0x9137c021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w469 : WordOk verifyBytes Sphincs.SphincsVerify.code 469 0x210e98 0x97fffe05 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w470 : WordOk verifyBytes Sphincs.SphincsVerify.code 470 0x210e9c 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w471 : WordOk verifyBytes Sphincs.SphincsVerify.code 471 0x210ea0 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w472 : WordOk verifyBytes Sphincs.SphincsVerify.code 472 0x210ea4 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w473 : WordOk verifyBytes Sphincs.SphincsVerify.code 473 0x210ea8 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w474 : WordOk verifyBytes Sphincs.SphincsVerify.code 474 0x210eac 0x91238021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w475 : WordOk verifyBytes Sphincs.SphincsVerify.code 475 0x210eb0 0x914017f4 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w476 : WordOk verifyBytes Sphincs.SphincsVerify.code 476 0x210eb4 0x91204294 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w477 : WordOk verifyBytes Sphincs.SphincsVerify.code 477 0x210eb8 0x97fffdfd := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w478 : WordOk verifyBytes Sphincs.SphincsVerify.code 478 0x210ebc 0x79402308 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w479 : WordOk verifyBytes Sphincs.SphincsVerify.code 479 0x210ec0 0x910173f9 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w480 : WordOk verifyBytes Sphincs.SphincsVerify.code 480 0x210ec4 0xf95397e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w481 : WordOk verifyBytes Sphincs.SphincsVerify.code 481 0x210ec8 0xf9539bea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w482 : WordOk verifyBytes Sphincs.SphincsVerify.code 482 0x210ecc 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w483 : WordOk verifyBytes Sphincs.SphincsVerify.code 483 0x210ed0 0x8b150335 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w484 : WordOk verifyBytes Sphincs.SphincsVerify.code 484 0x210ed4 0x910173e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w485 : WordOk verifyBytes Sphincs.SphincsVerify.code 485 0x210ed8 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w486 : WordOk verifyBytes Sphincs.SphincsVerify.code 486 0x210edc 0x5282b502 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w487 : WordOk verifyBytes Sphincs.SphincsVerify.code 487 0x210ee0 0x790022a8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w488 : WordOk verifyBytes Sphincs.SphincsVerify.code 488 0x210ee4 0x5282b518 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w489 : WordOk verifyBytes Sphincs.SphincsVerify.code 489 0x210ee8 0xf9135ee9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w490 : WordOk verifyBytes Sphincs.SphincsVerify.code 490 0x210eec 0xf91362ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w491 : WordOk verifyBytes Sphincs.SphincsVerify.code 491 0x210ef0 0x97fffdef := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w492 : WordOk verifyBytes Sphincs.SphincsVerify.code 492 0x210ef4 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w493 : WordOk verifyBytes Sphincs.SphincsVerify.code 493 0x210ef8 0x8b180320 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w494 : WordOk verifyBytes Sphincs.SphincsVerify.code 494 0x210efc 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w495 : WordOk verifyBytes Sphincs.SphincsVerify.code 495 0x210f00 0x910f4021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w496 : WordOk verifyBytes Sphincs.SphincsVerify.code 496 0x210f04 0x97fffdea := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w497 : WordOk verifyBytes Sphincs.SphincsVerify.code 497 0x210f08 0x52835788 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w498 : WordOk verifyBytes Sphincs.SphincsVerify.code 498 0x210f0c 0x91400fe1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w499 : WordOk verifyBytes Sphincs.SphincsVerify.code 499 0x210f10 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w500 : WordOk verifyBytes Sphincs.SphincsVerify.code 500 0x210f14 0x8b080320 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w501 : WordOk verifyBytes Sphincs.SphincsVerify.code 501 0x210f18 0x913b0021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w502 : WordOk verifyBytes Sphincs.SphincsVerify.code 502 0x210f1c 0xb91b17f6 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w503 : WordOk verifyBytes Sphincs.SphincsVerify.code 503 0x210f20 0x97fffde3 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w504 : WordOk verifyBytes Sphincs.SphincsVerify.code 504 0x210f24 0x5283fa08 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w505 : WordOk verifyBytes Sphincs.SphincsVerify.code 505 0x210f28 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w506 : WordOk verifyBytes Sphincs.SphincsVerify.code 506 0x210f2c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w507 : WordOk verifyBytes Sphincs.SphincsVerify.code 507 0x210f30 0x8b080320 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w508 : WordOk verifyBytes Sphincs.SphincsVerify.code 508 0x210f34 0x91204021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w509 : WordOk verifyBytes Sphincs.SphincsVerify.code 509 0x210f38 0xb9202bfa := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w510 : WordOk verifyBytes Sphincs.SphincsVerify.code 510 0x210f3c 0x910173f6 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w511 : WordOk verifyBytes Sphincs.SphincsVerify.code 511 0x210f40 0x97fffddb := by
  word_ok (apply Encodes.bl)

/-- Words 448 to 511. -/
theorem verify_words7 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 448 0x210e44 0xf9535e88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 449 0x210e48 0x7903a76a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 450 0x210e4c 0xa9002568 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 451 0x210e50 0xb9402be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 452 0x210e54 0xb94023e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 453 0x210e58 0x5ac00916 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 454 0x210e5c 0xb9401be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 455 0x210e60 0x5ac0093a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 456 0x210e64 0x5ac00913 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 457 0x210e68 0x97fffe11 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 458 0x210e6c 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 459 0x210e70 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 460 0x210e74 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 461 0x210e78 0x9137c000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 462 0x210e7c 0x910c0021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 463 0x210e80 0x97fffe0b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 464 0x210e84 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 465 0x210e88 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 466 0x210e8c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 467 0x210e90 0x91238000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 468 0x210e94 0x9137c021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 469 0x210e98 0x97fffe05 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 470 0x210e9c 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 471 0x210ea0 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 472 0x210ea4 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 473 0x210ea8 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 474 0x210eac 0x91238021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 475 0x210eb0 0x914017f4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 476 0x210eb4 0x91204294 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 477 0x210eb8 0x97fffdfd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 478 0x210ebc 0x79402308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 479 0x210ec0 0x910173f9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 480 0x210ec4 0xf95397e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 481 0x210ec8 0xf9539bea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 482 0x210ecc 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 483 0x210ed0 0x8b150335 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 484 0x210ed4 0x910173e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 485 0x210ed8 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 486 0x210edc 0x5282b502 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 487 0x210ee0 0x790022a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 488 0x210ee4 0x5282b518 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 489 0x210ee8 0xf9135ee9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 490 0x210eec 0xf91362ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 491 0x210ef0 0x97fffdef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 492 0x210ef4 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 493 0x210ef8 0x8b180320 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 494 0x210efc 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 495 0x210f00 0x910f4021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 496 0x210f04 0x97fffdea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 497 0x210f08 0x52835788 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 498 0x210f0c 0x91400fe1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 499 0x210f10 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 500 0x210f14 0x8b080320 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 501 0x210f18 0x913b0021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 502 0x210f1c 0xb91b17f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 503 0x210f20 0x97fffde3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 504 0x210f24 0x5283fa08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 505 0x210f28 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 506 0x210f2c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 507 0x210f30 0x8b080320 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 508 0x210f34 0x91204021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 509 0x210f38 0xb9202bfa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 510 0x210f3c 0x910173f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 511 0x210f40 0x97fffddb :=
  ⟨verify_w448, verify_w449, verify_w450, verify_w451, verify_w452, verify_w453, verify_w454,
    verify_w455, verify_w456, verify_w457, verify_w458, verify_w459, verify_w460, verify_w461,
    verify_w462, verify_w463, verify_w464, verify_w465, verify_w466, verify_w467, verify_w468,
    verify_w469, verify_w470, verify_w471, verify_w472, verify_w473, verify_w474, verify_w475,
    verify_w476, verify_w477, verify_w478, verify_w479, verify_w480, verify_w481, verify_w482,
    verify_w483, verify_w484, verify_w485, verify_w486, verify_w487, verify_w488, verify_w489,
    verify_w490, verify_w491, verify_w492, verify_w493, verify_w494, verify_w495, verify_w496,
    verify_w497, verify_w498, verify_w499, verify_w500, verify_w501, verify_w502, verify_w503,
    verify_w504, verify_w505, verify_w506, verify_w507, verify_w508, verify_w509, verify_w510,
    verify_w511⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words7
