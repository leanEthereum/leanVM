module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 512 to 575 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w512 : WordOk verifyBytes Sphincs.SphincsVerify.code 512 0x210f44 0x52849c88 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w513 : WordOk verifyBytes Sphincs.SphincsVerify.code 513 0x210f48 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w514 : WordOk verifyBytes Sphincs.SphincsVerify.code 514 0x210f4c 0x52803a82 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w515 : WordOk verifyBytes Sphincs.SphincsVerify.code 515 0x210f50 0x8b0802c0 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w516 : WordOk verifyBytes Sphincs.SphincsVerify.code 516 0x210f54 0x911d0021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w517 : WordOk verifyBytes Sphincs.SphincsVerify.code 517 0x210f58 0xb9253ff3 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w518 : WordOk verifyBytes Sphincs.SphincsVerify.code 518 0x210f5c 0x97fffdd4 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w519 : WordOk verifyBytes Sphincs.SphincsVerify.code 519 0x210f60 0xf9535ee8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w520 : WordOk verifyBytes Sphincs.SphincsVerify.code 520 0x210f64 0xf95362e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w521 : WordOk verifyBytes Sphincs.SphincsVerify.code 521 0x210f68 0x91400beb := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w522 : WordOk verifyBytes Sphincs.SphincsVerify.code 522 0x210f6c 0x794022aa := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w523 : WordOk verifyBytes Sphincs.SphincsVerify.code 523 0x210f70 0x9124616b := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w524 : WordOk verifyBytes Sphincs.SphincsVerify.code 524 0x210f74 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w525 : WordOk verifyBytes Sphincs.SphincsVerify.code 525 0x210f78 0xf9148fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w526 : WordOk verifyBytes Sphincs.SphincsVerify.code 526 0x210f7c 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w527 : WordOk verifyBytes Sphincs.SphincsVerify.code 527 0x210f80 0x91348000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w528 : WordOk verifyBytes Sphincs.SphincsVerify.code 528 0x210f84 0xf91493e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w529 : WordOk verifyBytes Sphincs.SphincsVerify.code 529 0x210f88 0xa943a7e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w530 : WordOk verifyBytes Sphincs.SphincsVerify.code 530 0x210f8c 0x7903d36a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w531 : WordOk verifyBytes Sphincs.SphincsVerify.code 531 0x210f90 0x9100e3ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w532 : WordOk verifyBytes Sphincs.SphincsVerify.code 532 0x210f94 0xf9401bfb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w533 : WordOk verifyBytes Sphincs.SphincsVerify.code 533 0x210f98 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w534 : WordOk verifyBytes Sphincs.SphincsVerify.code 534 0x210f9c 0x52801082 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w535 : WordOk verifyBytes Sphincs.SphincsVerify.code 535 0x210fa0 0xf801a169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w536 : WordOk verifyBytes Sphincs.SphincsVerify.code 536 0x210fa4 0xf8412149 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w537 : WordOk verifyBytes Sphincs.SphincsVerify.code 537 0x210fa8 0xf8012168 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w538 : WordOk verifyBytes Sphincs.SphincsVerify.code 538 0x210fac 0x794093e8 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w539 : WordOk verifyBytes Sphincs.SphincsVerify.code 539 0x210fb0 0xf8024169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w540 : WordOk verifyBytes Sphincs.SphincsVerify.code 540 0x210fb4 0x78422149 := by
  word_ok (apply Encodes.ldurh)

set_option maxRecDepth 100000 in
theorem verify_w541 : WordOk verifyBytes Sphincs.SphincsVerify.code 541 0x210fb8 0x79004568 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w542 : WordOk verifyBytes Sphincs.SphincsVerify.code 542 0x210fbc 0xf841a148 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem verify_w543 : WordOk verifyBytes Sphincs.SphincsVerify.code 543 0x210fc0 0x90ffff8a := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem verify_w544 : WordOk verifyBytes Sphincs.SphincsVerify.code 544 0x210fc4 0x910ce54a := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w545 : WordOk verifyBytes Sphincs.SphincsVerify.code 545 0x210fc8 0x79006969 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w546 : WordOk verifyBytes Sphincs.SphincsVerify.code 546 0x210fcc 0xf9401149 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w547 : WordOk verifyBytes Sphincs.SphincsVerify.code 547 0x210fd0 0xf802c168 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w548 : WordOk verifyBytes Sphincs.SphincsVerify.code 548 0x210fd4 0x52864688 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w549 : WordOk verifyBytes Sphincs.SphincsVerify.code 549 0x210fd8 0x7900bd68 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w550 : WordOk verifyBytes Sphincs.SphincsVerify.code 550 0x210fdc 0xf8056169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w551 : WordOk verifyBytes Sphincs.SphincsVerify.code 551 0x210fe0 0xa9402548 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w552 : WordOk verifyBytes Sphincs.SphincsVerify.code 552 0x210fe4 0xf8036168 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w553 : WordOk verifyBytes Sphincs.SphincsVerify.code 553 0x210fe8 0xf803e169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w554 : WordOk verifyBytes Sphincs.SphincsVerify.code 554 0x210fec 0xa9412548 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w555 : WordOk verifyBytes Sphincs.SphincsVerify.code 555 0x210ff0 0xf8046168 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w556 : WordOk verifyBytes Sphincs.SphincsVerify.code 556 0x210ff4 0xb9402368 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w557 : WordOk verifyBytes Sphincs.SphincsVerify.code 557 0x210ff8 0xf804e169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w558 : WordOk verifyBytes Sphincs.SphincsVerify.code 558 0x210ffc 0xb9299be8 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w559 : WordOk verifyBytes Sphincs.SphincsVerify.code 559 0x211000 0xa9402369 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w560 : WordOk verifyBytes Sphincs.SphincsVerify.code 560 0x211004 0xf914c3e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w561 : WordOk verifyBytes Sphincs.SphincsVerify.code 561 0x211008 0xa941236a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w562 : WordOk verifyBytes Sphincs.SphincsVerify.code 562 0x21100c 0xf914bfe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w563 : WordOk verifyBytes Sphincs.SphincsVerify.code 563 0x211010 0xf914c7ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w564 : WordOk verifyBytes Sphincs.SphincsVerify.code 564 0x211014 0xf914cbe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w565 : WordOk verifyBytes Sphincs.SphincsVerify.code 565 0x211018 0x97fffda5 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w566 : WordOk verifyBytes Sphincs.SphincsVerify.code 566 0x21101c 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w567 : WordOk verifyBytes Sphincs.SphincsVerify.code 567 0x211020 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w568 : WordOk verifyBytes Sphincs.SphincsVerify.code 568 0x211024 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w569 : WordOk verifyBytes Sphincs.SphincsVerify.code 569 0x211028 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w570 : WordOk verifyBytes Sphincs.SphincsVerify.code 570 0x21102c 0x97fffdb3 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w571 : WordOk verifyBytes Sphincs.SphincsVerify.code 571 0x211030 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w572 : WordOk verifyBytes Sphincs.SphincsVerify.code 572 0x211034 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w573 : WordOk verifyBytes Sphincs.SphincsVerify.code 573 0x211038 0x52801082 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w574 : WordOk verifyBytes Sphincs.SphincsVerify.code 574 0x21103c 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w575 : WordOk verifyBytes Sphincs.SphincsVerify.code 575 0x211040 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

/-- Words 512 to 575. -/
theorem verify_words8 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 512 0x210f44 0x52849c88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 513 0x210f48 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 514 0x210f4c 0x52803a82 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 515 0x210f50 0x8b0802c0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 516 0x210f54 0x911d0021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 517 0x210f58 0xb9253ff3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 518 0x210f5c 0x97fffdd4 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 519 0x210f60 0xf9535ee8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 520 0x210f64 0xf95362e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 521 0x210f68 0x91400beb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 522 0x210f6c 0x794022aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 523 0x210f70 0x9124616b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 524 0x210f74 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 525 0x210f78 0xf9148fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 526 0x210f7c 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 527 0x210f80 0x91348000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 528 0x210f84 0xf91493e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 529 0x210f88 0xa943a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 530 0x210f8c 0x7903d36a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 531 0x210f90 0x9100e3ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 532 0x210f94 0xf9401bfb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 533 0x210f98 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 534 0x210f9c 0x52801082 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 535 0x210fa0 0xf801a169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 536 0x210fa4 0xf8412149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 537 0x210fa8 0xf8012168 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 538 0x210fac 0x794093e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 539 0x210fb0 0xf8024169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 540 0x210fb4 0x78422149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 541 0x210fb8 0x79004568 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 542 0x210fbc 0xf841a148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 543 0x210fc0 0x90ffff8a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 544 0x210fc4 0x910ce54a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 545 0x210fc8 0x79006969 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 546 0x210fcc 0xf9401149 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 547 0x210fd0 0xf802c168 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 548 0x210fd4 0x52864688 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 549 0x210fd8 0x7900bd68 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 550 0x210fdc 0xf8056169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 551 0x210fe0 0xa9402548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 552 0x210fe4 0xf8036168 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 553 0x210fe8 0xf803e169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 554 0x210fec 0xa9412548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 555 0x210ff0 0xf8046168 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 556 0x210ff4 0xb9402368 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 557 0x210ff8 0xf804e169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 558 0x210ffc 0xb9299be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 559 0x211000 0xa9402369 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 560 0x211004 0xf914c3e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 561 0x211008 0xa941236a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 562 0x21100c 0xf914bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 563 0x211010 0xf914c7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 564 0x211014 0xf914cbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 565 0x211018 0x97fffda5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 566 0x21101c 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 567 0x211020 0x2a1f03e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 568 0x211024 0x52802b02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 569 0x211028 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 570 0x21102c 0x97fffdb3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 571 0x211030 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 572 0x211034 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 573 0x211038 0x52801082 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 574 0x21103c 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 575 0x211040 0x91348021 :=
  ⟨verify_w512, verify_w513, verify_w514, verify_w515, verify_w516, verify_w517, verify_w518,
    verify_w519, verify_w520, verify_w521, verify_w522, verify_w523, verify_w524, verify_w525,
    verify_w526, verify_w527, verify_w528, verify_w529, verify_w530, verify_w531, verify_w532,
    verify_w533, verify_w534, verify_w535, verify_w536, verify_w537, verify_w538, verify_w539,
    verify_w540, verify_w541, verify_w542, verify_w543, verify_w544, verify_w545, verify_w546,
    verify_w547, verify_w548, verify_w549, verify_w550, verify_w551, verify_w552, verify_w553,
    verify_w554, verify_w555, verify_w556, verify_w557, verify_w558, verify_w559, verify_w560,
    verify_w561, verify_w562, verify_w563, verify_w564, verify_w565, verify_w566, verify_w567,
    verify_w568, verify_w569, verify_w570, verify_w571, verify_w572, verify_w573, verify_w574,
    verify_w575⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words8
