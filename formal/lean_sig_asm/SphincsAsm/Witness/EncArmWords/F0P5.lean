module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 320 to 383 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w320 : WordOk verifyBytes Sphincs.SphincsVerify.code 320 0x210c44 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w321 : WordOk verifyBytes Sphincs.SphincsVerify.code 321 0x210c48 0xa9002a69 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w322 : WordOk verifyBytes Sphincs.SphincsVerify.code 322 0x210c4c 0x79023d88 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w323 : WordOk verifyBytes Sphincs.SphincsVerify.code 323 0x210c50 0x97fffe97 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w324 : WordOk verifyBytes Sphincs.SphincsVerify.code 324 0x210c54 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w325 : WordOk verifyBytes Sphincs.SphincsVerify.code 325 0x210c58 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w326 : WordOk verifyBytes Sphincs.SphincsVerify.code 326 0x210c5c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w327 : WordOk verifyBytes Sphincs.SphincsVerify.code 327 0x210c60 0x9137c000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w328 : WordOk verifyBytes Sphincs.SphincsVerify.code 328 0x210c64 0x910c0021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w329 : WordOk verifyBytes Sphincs.SphincsVerify.code 329 0x210c68 0x97fffe91 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w330 : WordOk verifyBytes Sphincs.SphincsVerify.code 330 0x210c6c 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w331 : WordOk verifyBytes Sphincs.SphincsVerify.code 331 0x210c70 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w332 : WordOk verifyBytes Sphincs.SphincsVerify.code 332 0x210c74 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w333 : WordOk verifyBytes Sphincs.SphincsVerify.code 333 0x210c78 0x91238000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w334 : WordOk verifyBytes Sphincs.SphincsVerify.code 334 0x210c7c 0x9137c021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w335 : WordOk verifyBytes Sphincs.SphincsVerify.code 335 0x210c80 0x97fffe8b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w336 : WordOk verifyBytes Sphincs.SphincsVerify.code 336 0x210c84 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w337 : WordOk verifyBytes Sphincs.SphincsVerify.code 337 0x210c88 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w338 : WordOk verifyBytes Sphincs.SphincsVerify.code 338 0x210c8c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w339 : WordOk verifyBytes Sphincs.SphincsVerify.code 339 0x210c90 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w340 : WordOk verifyBytes Sphincs.SphincsVerify.code 340 0x210c94 0x91238021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w341 : WordOk verifyBytes Sphincs.SphincsVerify.code 341 0x210c98 0x97fffe85 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w342 : WordOk verifyBytes Sphincs.SphincsVerify.code 342 0x210c9c 0x91400fe0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w343 : WordOk verifyBytes Sphincs.SphincsVerify.code 343 0x210ca0 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w344 : WordOk verifyBytes Sphincs.SphincsVerify.code 344 0x210ca4 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w345 : WordOk verifyBytes Sphincs.SphincsVerify.code 345 0x210ca8 0x913b0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w346 : WordOk verifyBytes Sphincs.SphincsVerify.code 346 0x210cac 0x91204021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w347 : WordOk verifyBytes Sphincs.SphincsVerify.code 347 0x210cb0 0x97fffe7f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w348 : WordOk verifyBytes Sphincs.SphincsVerify.code 348 0x210cb4 0xb94b4b69 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w349 : WordOk verifyBytes Sphincs.SphincsVerify.code 349 0x210cb8 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w350 : WordOk verifyBytes Sphincs.SphincsVerify.code 350 0x210cbc 0xb9001be9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w351 : WordOk verifyBytes Sphincs.SphincsVerify.code 351 0x210cc0 0x528420c9 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w352 : WordOk verifyBytes Sphincs.SphincsVerify.code 352 0x210cc4 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w353 : WordOk verifyBytes Sphincs.SphincsVerify.code 353 0x210cc8 0x8b08012a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w354 : WordOk verifyBytes Sphincs.SphincsVerify.code 354 0x210ccc 0x8b08032c := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w355 : WordOk verifyBytes Sphincs.SphincsVerify.code 355 0x210cd0 0x91004908 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w356 : WordOk verifyBytes Sphincs.SphincsVerify.code 356 0x210cd4 0xa940354b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w357 : WordOk verifyBytes Sphincs.SphincsVerify.code 357 0x210cd8 0x7940214a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w358 : WordOk verifyBytes Sphincs.SphincsVerify.code 358 0x210cdc 0xf114411f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w359 : WordOk verifyBytes Sphincs.SphincsVerify.code 359 0x210ce0 0x7900218a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w360 : WordOk verifyBytes Sphincs.SphincsVerify.code 360 0x210ce4 0xa900358b := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w361 : WordOk verifyBytes Sphincs.SphincsVerify.code 361 0x210ce8 0x54ffff01 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w362 : WordOk verifyBytes Sphincs.SphincsVerify.code 362 0x210cec 0x91400be8 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w363 : WordOk verifyBytes Sphincs.SphincsVerify.code 363 0x210cf0 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w364 : WordOk verifyBytes Sphincs.SphincsVerify.code 364 0x210cf4 0x910173e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w365 : WordOk verifyBytes Sphincs.SphincsVerify.code 365 0x210cf8 0x911d0108 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w366 : WordOk verifyBytes Sphincs.SphincsVerify.code 366 0x210cfc 0x91348000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w367 : WordOk verifyBytes Sphincs.SphincsVerify.code 367 0x210d00 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w368 : WordOk verifyBytes Sphincs.SphincsVerify.code 368 0x210d04 0x91067913 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w369 : WordOk verifyBytes Sphincs.SphincsVerify.code 369 0x210d08 0x9106311a := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w370 : WordOk verifyBytes Sphincs.SphincsVerify.code 370 0x210d0c 0x9105e91c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w371 : WordOk verifyBytes Sphincs.SphincsVerify.code 371 0x210d10 0x91055916 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w372 : WordOk verifyBytes Sphincs.SphincsVerify.code 372 0x210d14 0x91051115 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w373 : WordOk verifyBytes Sphincs.SphincsVerify.code 373 0x210d18 0x9104c919 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w374 : WordOk verifyBytes Sphincs.SphincsVerify.code 374 0x210d1c 0x91070908 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w375 : WordOk verifyBytes Sphincs.SphincsVerify.code 375 0x210d20 0xf9000be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w376 : WordOk verifyBytes Sphincs.SphincsVerify.code 376 0x210d24 0x97fffe62 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w377 : WordOk verifyBytes Sphincs.SphincsVerify.code 377 0x210d28 0x5284c2c8 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w378 : WordOk verifyBytes Sphincs.SphincsVerify.code 378 0x210d2c 0x91400bfb := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w379 : WordOk verifyBytes Sphincs.SphincsVerify.code 379 0x210d30 0x5284c50b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w380 : WordOk verifyBytes Sphincs.SphincsVerify.code 380 0x210d34 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w381 : WordOk verifyBytes Sphincs.SphincsVerify.code 381 0x210d38 0x911d037b := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w382 : WordOk verifyBytes Sphincs.SphincsVerify.code 382 0x210d3c 0x8b0b028b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w383 : WordOk verifyBytes Sphincs.SphincsVerify.code 383 0x210d40 0xa9402909 := by
  word_ok (apply Encodes.ldp64 none)

/-- Words 320 to 383. -/
theorem verify_words5 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 320 0x210c44 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 321 0x210c48 0xa9002a69 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 322 0x210c4c 0x79023d88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 323 0x210c50 0x97fffe97 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 324 0x210c54 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 325 0x210c58 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 326 0x210c5c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 327 0x210c60 0x9137c000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 328 0x210c64 0x910c0021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 329 0x210c68 0x97fffe91 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 330 0x210c6c 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 331 0x210c70 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 332 0x210c74 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 333 0x210c78 0x91238000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 334 0x210c7c 0x9137c021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 335 0x210c80 0x97fffe8b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 336 0x210c84 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 337 0x210c88 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 338 0x210c8c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 339 0x210c90 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 340 0x210c94 0x91238021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 341 0x210c98 0x97fffe85 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 342 0x210c9c 0x91400fe0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 343 0x210ca0 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 344 0x210ca4 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 345 0x210ca8 0x913b0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 346 0x210cac 0x91204021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 347 0x210cb0 0x97fffe7f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 348 0x210cb4 0xb94b4b69 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 349 0x210cb8 0xaa1f03e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 350 0x210cbc 0xb9001be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 351 0x210cc0 0x528420c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 352 0x210cc4 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 353 0x210cc8 0x8b08012a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 354 0x210ccc 0x8b08032c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 355 0x210cd0 0x91004908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 356 0x210cd4 0xa940354b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 357 0x210cd8 0x7940214a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 358 0x210cdc 0xf114411f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 359 0x210ce0 0x7900218a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 360 0x210ce4 0xa900358b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 361 0x210ce8 0x54ffff01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 362 0x210cec 0x91400be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 363 0x210cf0 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 364 0x210cf4 0x910173e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 365 0x210cf8 0x911d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 366 0x210cfc 0x91348000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 367 0x210d00 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 368 0x210d04 0x91067913 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 369 0x210d08 0x9106311a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 370 0x210d0c 0x9105e91c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 371 0x210d10 0x91055916 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 372 0x210d14 0x91051115 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 373 0x210d18 0x9104c919 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 374 0x210d1c 0x91070908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 375 0x210d20 0xf9000be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 376 0x210d24 0x97fffe62 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 377 0x210d28 0x5284c2c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 378 0x210d2c 0x91400bfb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 379 0x210d30 0x5284c50b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 380 0x210d34 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 381 0x210d38 0x911d037b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 382 0x210d3c 0x8b0b028b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 383 0x210d40 0xa9402909 :=
  ⟨verify_w320, verify_w321, verify_w322, verify_w323, verify_w324, verify_w325, verify_w326,
    verify_w327, verify_w328, verify_w329, verify_w330, verify_w331, verify_w332, verify_w333,
    verify_w334, verify_w335, verify_w336, verify_w337, verify_w338, verify_w339, verify_w340,
    verify_w341, verify_w342, verify_w343, verify_w344, verify_w345, verify_w346, verify_w347,
    verify_w348, verify_w349, verify_w350, verify_w351, verify_w352, verify_w353, verify_w354,
    verify_w355, verify_w356, verify_w357, verify_w358, verify_w359, verify_w360, verify_w361,
    verify_w362, verify_w363, verify_w364, verify_w365, verify_w366, verify_w367, verify_w368,
    verify_w369, verify_w370, verify_w371, verify_w372, verify_w373, verify_w374, verify_w375,
    verify_w376, verify_w377, verify_w378, verify_w379, verify_w380, verify_w381, verify_w382,
    verify_w383⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words5
