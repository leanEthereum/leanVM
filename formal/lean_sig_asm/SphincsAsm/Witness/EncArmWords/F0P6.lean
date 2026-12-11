module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 384 to 447 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w384 : WordOk verifyBytes Sphincs.SphincsVerify.code 384 0x210d44 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w385 : WordOk verifyBytes Sphincs.SphincsVerify.code 385 0x210d48 0x7940216b := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w386 : WordOk verifyBytes Sphincs.SphincsVerify.code 386 0x210d4c 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w387 : WordOk verifyBytes Sphincs.SphincsVerify.code 387 0x210d50 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w388 : WordOk verifyBytes Sphincs.SphincsVerify.code 388 0x210d54 0x79026368 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w389 : WordOk verifyBytes Sphincs.SphincsVerify.code 389 0x210d58 0x5284c748 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w390 : WordOk verifyBytes Sphincs.SphincsVerify.code 390 0x210d5c 0x910c0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w391 : WordOk verifyBytes Sphincs.SphincsVerify.code 391 0x210d60 0xf91433e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w392 : WordOk verifyBytes Sphincs.SphincsVerify.code 392 0x210d64 0xf9531689 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w393 : WordOk verifyBytes Sphincs.SphincsVerify.code 393 0x210d68 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w394 : WordOk verifyBytes Sphincs.SphincsVerify.code 394 0x210d6c 0xf91437ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w395 : WordOk verifyBytes Sphincs.SphincsVerify.code 395 0x210d70 0xf9531a8a := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w396 : WordOk verifyBytes Sphincs.SphincsVerify.code 396 0x210d74 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w397 : WordOk verifyBytes Sphincs.SphincsVerify.code 397 0x210d78 0x7902876b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w398 : WordOk verifyBytes Sphincs.SphincsVerify.code 398 0x210d7c 0x5284c98b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w399 : WordOk verifyBytes Sphincs.SphincsVerify.code 399 0x210d80 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w400 : WordOk verifyBytes Sphincs.SphincsVerify.code 400 0x210d84 0xa9002b29 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w401 : WordOk verifyBytes Sphincs.SphincsVerify.code 401 0x210d88 0xa9402909 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w402 : WordOk verifyBytes Sphincs.SphincsVerify.code 402 0x210d8c 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w403 : WordOk verifyBytes Sphincs.SphincsVerify.code 403 0x210d90 0x8b0b028b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w404 : WordOk verifyBytes Sphincs.SphincsVerify.code 404 0x210d94 0xa9002aa9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w405 : WordOk verifyBytes Sphincs.SphincsVerify.code 405 0x210d98 0x5284cbca := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w406 : WordOk verifyBytes Sphincs.SphincsVerify.code 406 0x210d9c 0x5284d715 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w407 : WordOk verifyBytes Sphincs.SphincsVerify.code 407 0x210da0 0x7902ab68 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w408 : WordOk verifyBytes Sphincs.SphincsVerify.code 408 0x210da4 0xa9402169 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w409 : WordOk verifyBytes Sphincs.SphincsVerify.code 409 0x210da8 0x8b0a028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w410 : WordOk verifyBytes Sphincs.SphincsVerify.code 410 0x210dac 0x7940216b := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w411 : WordOk verifyBytes Sphincs.SphincsVerify.code 411 0x210db0 0xa90022c9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w412 : WordOk verifyBytes Sphincs.SphincsVerify.code 412 0x210db4 0xa9402548 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w413 : WordOk verifyBytes Sphincs.SphincsVerify.code 413 0x210db8 0x7902cf6b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w414 : WordOk verifyBytes Sphincs.SphincsVerify.code 414 0x210dbc 0x5284ce0b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w415 : WordOk verifyBytes Sphincs.SphincsVerify.code 415 0x210dc0 0xf91457e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w416 : WordOk verifyBytes Sphincs.SphincsVerify.code 416 0x210dc4 0x79402148 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w417 : WordOk verifyBytes Sphincs.SphincsVerify.code 417 0x210dc8 0x8b0b028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w418 : WordOk verifyBytes Sphincs.SphincsVerify.code 418 0x210dcc 0xf9145be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w419 : WordOk verifyBytes Sphincs.SphincsVerify.code 419 0x210dd0 0xf9533a89 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w420 : WordOk verifyBytes Sphincs.SphincsVerify.code 420 0x210dd4 0x5284d04b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w421 : WordOk verifyBytes Sphincs.SphincsVerify.code 421 0x210dd8 0x7902f368 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w422 : WordOk verifyBytes Sphincs.SphincsVerify.code 422 0x210ddc 0xf9533e88 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w423 : WordOk verifyBytes Sphincs.SphincsVerify.code 423 0x210de0 0x7940214a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w424 : WordOk verifyBytes Sphincs.SphincsVerify.code 424 0x210de4 0x8b0b028b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w425 : WordOk verifyBytes Sphincs.SphincsVerify.code 425 0x210de8 0xa9002389 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w426 : WordOk verifyBytes Sphincs.SphincsVerify.code 426 0x210dec 0x5284d289 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w427 : WordOk verifyBytes Sphincs.SphincsVerify.code 427 0x210df0 0x7903176a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w428 : WordOk verifyBytes Sphincs.SphincsVerify.code 428 0x210df4 0xa940216a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w429 : WordOk verifyBytes Sphincs.SphincsVerify.code 429 0x210df8 0x7940216b := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w430 : WordOk verifyBytes Sphincs.SphincsVerify.code 430 0x210dfc 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w431 : WordOk verifyBytes Sphincs.SphincsVerify.code 431 0x210e00 0xa900234a := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w432 : WordOk verifyBytes Sphincs.SphincsVerify.code 432 0x210e04 0x5284d4ca := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w433 : WordOk verifyBytes Sphincs.SphincsVerify.code 433 0x210e08 0x79033b6b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w434 : WordOk verifyBytes Sphincs.SphincsVerify.code 434 0x210e0c 0xa940212b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w435 : WordOk verifyBytes Sphincs.SphincsVerify.code 435 0x210e10 0x79402129 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w436 : WordOk verifyBytes Sphincs.SphincsVerify.code 436 0x210e14 0x8b0a028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w437 : WordOk verifyBytes Sphincs.SphincsVerify.code 437 0x210e18 0xa900226b := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w438 : WordOk verifyBytes Sphincs.SphincsVerify.code 438 0x210e1c 0xf9400beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w439 : WordOk verifyBytes Sphincs.SphincsVerify.code 439 0x210e20 0x79035f69 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w440 : WordOk verifyBytes Sphincs.SphincsVerify.code 440 0x210e24 0xa9402548 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w441 : WordOk verifyBytes Sphincs.SphincsVerify.code 441 0x210e28 0xf9147be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w442 : WordOk verifyBytes Sphincs.SphincsVerify.code 442 0x210e2c 0x79402148 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w443 : WordOk verifyBytes Sphincs.SphincsVerify.code 443 0x210e30 0x8b15028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w444 : WordOk verifyBytes Sphincs.SphincsVerify.code 444 0x210e34 0xf9147fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w445 : WordOk verifyBytes Sphincs.SphincsVerify.code 445 0x210e38 0xf9536289 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w446 : WordOk verifyBytes Sphincs.SphincsVerify.code 446 0x210e3c 0x7940214a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w447 : WordOk verifyBytes Sphincs.SphincsVerify.code 447 0x210e40 0x79038368 := by
  word_ok (apply Encodes.strh_uimm)

/-- Words 384 to 447. -/
theorem verify_words6 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 384 0x210d44 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 385 0x210d48 0x7940216b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 386 0x210d4c 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 387 0x210d50 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 388 0x210d54 0x79026368 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 389 0x210d58 0x5284c748 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 390 0x210d5c 0x910c0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 391 0x210d60 0xf91433e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 392 0x210d64 0xf9531689 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 393 0x210d68 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 394 0x210d6c 0xf91437ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 395 0x210d70 0xf9531a8a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 396 0x210d74 0x91348021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 397 0x210d78 0x7902876b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 398 0x210d7c 0x5284c98b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 399 0x210d80 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 400 0x210d84 0xa9002b29 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 401 0x210d88 0xa9402909 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 402 0x210d8c 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 403 0x210d90 0x8b0b028b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 404 0x210d94 0xa9002aa9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 405 0x210d98 0x5284cbca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 406 0x210d9c 0x5284d715 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 407 0x210da0 0x7902ab68 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 408 0x210da4 0xa9402169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 409 0x210da8 0x8b0a028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 410 0x210dac 0x7940216b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 411 0x210db0 0xa90022c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 412 0x210db4 0xa9402548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 413 0x210db8 0x7902cf6b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 414 0x210dbc 0x5284ce0b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 415 0x210dc0 0xf91457e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 416 0x210dc4 0x79402148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 417 0x210dc8 0x8b0b028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 418 0x210dcc 0xf9145be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 419 0x210dd0 0xf9533a89 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 420 0x210dd4 0x5284d04b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 421 0x210dd8 0x7902f368 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 422 0x210ddc 0xf9533e88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 423 0x210de0 0x7940214a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 424 0x210de4 0x8b0b028b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 425 0x210de8 0xa9002389 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 426 0x210dec 0x5284d289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 427 0x210df0 0x7903176a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 428 0x210df4 0xa940216a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 429 0x210df8 0x7940216b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 430 0x210dfc 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 431 0x210e00 0xa900234a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 432 0x210e04 0x5284d4ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 433 0x210e08 0x79033b6b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 434 0x210e0c 0xa940212b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 435 0x210e10 0x79402129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 436 0x210e14 0x8b0a028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 437 0x210e18 0xa900226b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 438 0x210e1c 0xf9400beb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 439 0x210e20 0x79035f69 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 440 0x210e24 0xa9402548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 441 0x210e28 0xf9147be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 442 0x210e2c 0x79402148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 443 0x210e30 0x8b15028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 444 0x210e34 0xf9147fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 445 0x210e38 0xf9536289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 446 0x210e3c 0x7940214a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 447 0x210e40 0x79038368 :=
  ⟨verify_w384, verify_w385, verify_w386, verify_w387, verify_w388, verify_w389, verify_w390,
    verify_w391, verify_w392, verify_w393, verify_w394, verify_w395, verify_w396, verify_w397,
    verify_w398, verify_w399, verify_w400, verify_w401, verify_w402, verify_w403, verify_w404,
    verify_w405, verify_w406, verify_w407, verify_w408, verify_w409, verify_w410, verify_w411,
    verify_w412, verify_w413, verify_w414, verify_w415, verify_w416, verify_w417, verify_w418,
    verify_w419, verify_w420, verify_w421, verify_w422, verify_w423, verify_w424, verify_w425,
    verify_w426, verify_w427, verify_w428, verify_w429, verify_w430, verify_w431, verify_w432,
    verify_w433, verify_w434, verify_w435, verify_w436, verify_w437, verify_w438, verify_w439,
    verify_w440, verify_w441, verify_w442, verify_w443, verify_w444, verify_w445, verify_w446,
    verify_w447⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words6
