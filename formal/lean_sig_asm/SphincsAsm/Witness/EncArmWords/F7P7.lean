module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 448 to 511 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w448 : WordOk wotsBytes Sphincs.WotsLeaf.code 448 0x213dd8 0xf9010be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w449 : WordOk wotsBytes Sphincs.WotsLeaf.code 449 0x213ddc 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w450 : WordOk wotsBytes Sphincs.WotsLeaf.code 450 0x213de0 0xf94117ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w451 : WordOk wotsBytes Sphincs.WotsLeaf.code 451 0x213de4 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w452 : WordOk wotsBytes Sphincs.WotsLeaf.code 452 0x213de8 0xf9411bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w453 : WordOk wotsBytes Sphincs.WotsLeaf.code 453 0x213dec 0xf9411fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w454 : WordOk wotsBytes Sphincs.WotsLeaf.code 454 0x213df0 0xf90113e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w455 : WordOk wotsBytes Sphincs.WotsLeaf.code 455 0x213df4 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w456 : WordOk wotsBytes Sphincs.WotsLeaf.code 456 0x213df8 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w457 : WordOk wotsBytes Sphincs.WotsLeaf.code 457 0x213dfc 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w458 : WordOk wotsBytes Sphincs.WotsLeaf.code 458 0x213e00 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w459 : WordOk wotsBytes Sphincs.WotsLeaf.code 459 0x213e04 0xf9010fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w460 : WordOk wotsBytes Sphincs.WotsLeaf.code 460 0x213e08 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w461 : WordOk wotsBytes Sphincs.WotsLeaf.code 461 0x213e0c 0xf9418fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w462 : WordOk wotsBytes Sphincs.WotsLeaf.code 462 0x213e10 0xf90117e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w463 : WordOk wotsBytes Sphincs.WotsLeaf.code 463 0x213e14 0xf9412be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w464 : WordOk wotsBytes Sphincs.WotsLeaf.code 464 0x213e18 0xf94127ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w465 : WordOk wotsBytes Sphincs.WotsLeaf.code 465 0x213e1c 0xf94193ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w466 : WordOk wotsBytes Sphincs.WotsLeaf.code 466 0x213e20 0xf9011be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w467 : WordOk wotsBytes Sphincs.WotsLeaf.code 467 0x213e24 0xf9412fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w468 : WordOk wotsBytes Sphincs.WotsLeaf.code 468 0x213e28 0xf9413ff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w469 : WordOk wotsBytes Sphincs.WotsLeaf.code 469 0x213e2c 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w470 : WordOk wotsBytes Sphincs.WotsLeaf.code 470 0x213e30 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w471 : WordOk wotsBytes Sphincs.WotsLeaf.code 471 0x213e34 0xf9011fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w472 : WordOk wotsBytes Sphincs.WotsLeaf.code 472 0x213e38 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w473 : WordOk wotsBytes Sphincs.WotsLeaf.code 473 0x213e3c 0xf94197ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w474 : WordOk wotsBytes Sphincs.WotsLeaf.code 474 0x213e40 0xf90123eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w475 : WordOk wotsBytes Sphincs.WotsLeaf.code 475 0x213e44 0xf94133eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w476 : WordOk wotsBytes Sphincs.WotsLeaf.code 476 0x213e48 0xf9419bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w477 : WordOk wotsBytes Sphincs.WotsLeaf.code 477 0x213e4c 0xf9012be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w478 : WordOk wotsBytes Sphincs.WotsLeaf.code 478 0x213e50 0xf94137e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w479 : WordOk wotsBytes Sphincs.WotsLeaf.code 479 0x213e54 0xf90127ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w480 : WordOk wotsBytes Sphincs.WotsLeaf.code 480 0x213e58 0xf941a3ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w481 : WordOk wotsBytes Sphincs.WotsLeaf.code 481 0x213e5c 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w482 : WordOk wotsBytes Sphincs.WotsLeaf.code 482 0x213e60 0xf9419feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w483 : WordOk wotsBytes Sphincs.WotsLeaf.code 483 0x213e64 0xf9012fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w484 : WordOk wotsBytes Sphincs.WotsLeaf.code 484 0x213e68 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w485 : WordOk wotsBytes Sphincs.WotsLeaf.code 485 0x213e6c 0xf9413be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w486 : WordOk wotsBytes Sphincs.WotsLeaf.code 486 0x213e70 0xf90133ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w487 : WordOk wotsBytes Sphincs.WotsLeaf.code 487 0x213e74 0xf90137e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w488 : WordOk wotsBytes Sphincs.WotsLeaf.code 488 0x213e78 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w489 : WordOk wotsBytes Sphincs.WotsLeaf.code 489 0x213e7c 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w490 : WordOk wotsBytes Sphincs.WotsLeaf.code 490 0x213e80 0xf9013fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w491 : WordOk wotsBytes Sphincs.WotsLeaf.code 491 0x213e84 0xf9013be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w492 : WordOk wotsBytes Sphincs.WotsLeaf.code 492 0x213e88 0x97fffc36 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w493 : WordOk wotsBytes Sphincs.WotsLeaf.code 493 0x213e8c 0xaa1f03f9 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w494 : WordOk wotsBytes Sphincs.WotsLeaf.code 494 0x213e90 0xf901a7ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w495 : WordOk wotsBytes Sphincs.WotsLeaf.code 495 0x213e94 0x9100079c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w496 : WordOk wotsBytes Sphincs.WotsLeaf.code 496 0x213e98 0x9131c3f7 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w497 : WordOk wotsBytes Sphincs.WotsLeaf.code 497 0x213e9c 0x528002d5 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w498 : WordOk wotsBytes Sphincs.WotsLeaf.code 498 0x213ea0 0x14000004 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w499 : WordOk wotsBytes Sphincs.WotsLeaf.code 499 0x213ea4 0xcb1802b5 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w500 : WordOk wotsBytes Sphincs.WotsLeaf.code 500 0x213ea8 0x8b1802f7 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w501 : WordOk wotsBytes Sphincs.WotsLeaf.code 501 0x213eac 0xb4000b35 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem wots_w502 : WordOk wotsBytes Sphincs.WotsLeaf.code 502 0x213eb0 0xcb190368 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w503 : WordOk wotsBytes Sphincs.WotsLeaf.code 503 0x213eb4 0xeb0802bf := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w504 : WordOk wotsBytes Sphincs.WotsLeaf.code 504 0x213eb8 0x9a8832b8 := by
  word_ok (apply Encodes.csel .CC)

set_option maxRecDepth 100000 in
theorem wots_w505 : WordOk wotsBytes Sphincs.WotsLeaf.code 505 0x213ebc 0x8b190301 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w506 : WordOk wotsBytes Sphincs.WotsLeaf.code 506 0x213ec0 0xeb19003f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w507 : WordOk wotsBytes Sphincs.WotsLeaf.code 507 0x213ec4 0x540023c3 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem wots_w508 : WordOk wotsBytes Sphincs.WotsLeaf.code 508 0x213ec8 0xf102243f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w509 : WordOk wotsBytes Sphincs.WotsLeaf.code 509 0x213ecc 0x54002382 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem wots_w510 : WordOk wotsBytes Sphincs.WotsLeaf.code 510 0x213ed0 0x8b1902c0 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w511 : WordOk wotsBytes Sphincs.WotsLeaf.code 511 0x213ed4 0xaa1703e1 := by
  word_ok (apply Encodes.orr_s .LSL)

/-- Words 448 to 511. -/
theorem wots_words7 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 448 0x213dd8 0xf9010be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 449 0x213ddc 0xca0c0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 450 0x213de0 0xf94117ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 451 0x213de4 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 452 0x213de8 0xf9411bec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 453 0x213dec 0xf9411fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 454 0x213df0 0xf90113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 455 0x213df4 0xca0b0148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 456 0x213df8 0xca0e000b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 457 0x213dfc 0xca1201aa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 458 0x213e00 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 459 0x213e04 0xf9010fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 460 0x213e08 0xca0f0189 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 461 0x213e0c 0xf9418fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 462 0x213e10 0xf90117e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 463 0x213e14 0xf9412be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 464 0x213e18 0xf94127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 465 0x213e1c 0xf94193ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 466 0x213e20 0xf9011be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 467 0x213e24 0xf9412fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 468 0x213e28 0xf9413ff1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 469 0x213e2c 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 470 0x213e30 0xca10018c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 471 0x213e34 0xf9011fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 472 0x213e38 0xca0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 473 0x213e3c 0xf94197ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 474 0x213e40 0xf90123eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 475 0x213e44 0xf94133eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 476 0x213e48 0xf9419bed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 477 0x213e4c 0xf9012be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 478 0x213e50 0xf94137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 479 0x213e54 0xf90127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 480 0x213e58 0xf941a3ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 481 0x213e5c 0xca0a016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 482 0x213e60 0xf9419feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 483 0x213e64 0xf9012fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 484 0x213e68 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 485 0x213e6c 0xf9413be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 486 0x213e70 0xf90133ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 487 0x213e74 0xf90137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 488 0x213e78 0xca0c0228 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 489 0x213e7c 0xca0b0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 490 0x213e80 0xf9013fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 491 0x213e84 0xf9013be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 492 0x213e88 0x97fffc36 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 493 0x213e8c 0xaa1f03f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 494 0x213e90 0xf901a7ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 495 0x213e94 0x9100079c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 496 0x213e98 0x9131c3f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 497 0x213e9c 0x528002d5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 498 0x213ea0 0x14000004 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 499 0x213ea4 0xcb1802b5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 500 0x213ea8 0x8b1802f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 501 0x213eac 0xb4000b35 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 502 0x213eb0 0xcb190368 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 503 0x213eb4 0xeb0802bf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 504 0x213eb8 0x9a8832b8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 505 0x213ebc 0x8b190301 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 506 0x213ec0 0xeb19003f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 507 0x213ec4 0x540023c3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 508 0x213ec8 0xf102243f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 509 0x213ecc 0x54002382 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 510 0x213ed0 0x8b1902c0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 511 0x213ed4 0xaa1703e1 :=
  ⟨wots_w448, wots_w449, wots_w450, wots_w451, wots_w452, wots_w453, wots_w454, wots_w455,
    wots_w456, wots_w457, wots_w458, wots_w459, wots_w460, wots_w461, wots_w462, wots_w463,
    wots_w464, wots_w465, wots_w466, wots_w467, wots_w468, wots_w469, wots_w470, wots_w471,
    wots_w472, wots_w473, wots_w474, wots_w475, wots_w476, wots_w477, wots_w478, wots_w479,
    wots_w480, wots_w481, wots_w482, wots_w483, wots_w484, wots_w485, wots_w486, wots_w487,
    wots_w488, wots_w489, wots_w490, wots_w491, wots_w492, wots_w493, wots_w494, wots_w495,
    wots_w496, wots_w497, wots_w498, wots_w499, wots_w500, wots_w501, wots_w502, wots_w503,
    wots_w504, wots_w505, wots_w506, wots_w507, wots_w508, wots_w509, wots_w510, wots_w511⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words7
