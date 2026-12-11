module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 576 to 639 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w576 : WordOk verifyBytes Sphincs.SphincsVerify.code 576 0x211044 0x940008e6 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w577 : WordOk verifyBytes Sphincs.SphincsVerify.code 577 0x211048 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w578 : WordOk verifyBytes Sphincs.SphincsVerify.code 578 0x21104c 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w579 : WordOk verifyBytes Sphincs.SphincsVerify.code 579 0x211050 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w580 : WordOk verifyBytes Sphincs.SphincsVerify.code 580 0x211054 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w581 : WordOk verifyBytes Sphincs.SphincsVerify.code 581 0x211058 0x9400093b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w582 : WordOk verifyBytes Sphincs.SphincsVerify.code 582 0x21105c 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w583 : WordOk verifyBytes Sphincs.SphincsVerify.code 583 0x211060 0xf0ffff61 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem verify_w584 : WordOk verifyBytes Sphincs.SphincsVerify.code 584 0x211064 0x910d8c21 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w585 : WordOk verifyBytes Sphincs.SphincsVerify.code 585 0x211068 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w586 : WordOk verifyBytes Sphincs.SphincsVerify.code 586 0x21106c 0x52800022 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w587 : WordOk verifyBytes Sphincs.SphincsVerify.code 587 0x211070 0x940008db := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w588 : WordOk verifyBytes Sphincs.SphincsVerify.code 588 0x211074 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w589 : WordOk verifyBytes Sphincs.SphincsVerify.code 589 0x211078 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w590 : WordOk verifyBytes Sphincs.SphincsVerify.code 590 0x21107c 0x910c0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w591 : WordOk verifyBytes Sphincs.SphincsVerify.code 591 0x211080 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w592 : WordOk verifyBytes Sphincs.SphincsVerify.code 592 0x211084 0x94000930 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w593 : WordOk verifyBytes Sphincs.SphincsVerify.code 593 0x211088 0x91400fe9 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w594 : WordOk verifyBytes Sphincs.SphincsVerify.code 594 0x21108c 0x914017eb := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w595 : WordOk verifyBytes Sphincs.SphincsVerify.code 595 0x211090 0x914017f5 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w596 : WordOk verifyBytes Sphincs.SphincsVerify.code 596 0x211094 0x913b0129 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w597 : WordOk verifyBytes Sphincs.SphincsVerify.code 597 0x211098 0x910c016b := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w598 : WordOk verifyBytes Sphincs.SphincsVerify.code 598 0x21109c 0x912042b5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w599 : WordOk verifyBytes Sphincs.SphincsVerify.code 599 0x2110a0 0xb9544129 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w600 : WordOk verifyBytes Sphincs.SphincsVerify.code 600 0x2110a4 0xb840316a := by
  word_ok (apply Encodes.ldur32)

set_option maxRecDepth 100000 in
theorem verify_w601 : WordOk verifyBytes Sphincs.SphincsVerify.code 601 0x2110a8 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w602 : WordOk verifyBytes Sphincs.SphincsVerify.code 602 0x2110ac 0xb9053169 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w603 : WordOk verifyBytes Sphincs.SphincsVerify.code 603 0x2110b0 0x91400be9 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w604 : WordOk verifyBytes Sphincs.SphincsVerify.code 604 0x2110b4 0xb80232aa := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w605 : WordOk verifyBytes Sphincs.SphincsVerify.code 605 0x2110b8 0x91246129 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w606 : WordOk verifyBytes Sphincs.SphincsVerify.code 606 0x2110bc 0x528000ca := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w607 : WordOk verifyBytes Sphincs.SphincsVerify.code 607 0x2110c0 0xd343fd0d := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w608 : WordOk verifyBytes Sphincs.SphincsVerify.code 608 0x2110c4 0x9100090e := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w609 : WordOk verifyBytes Sphincs.SphincsVerify.code 609 0x2110c8 0x927f0512 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w610 : WordOk verifyBytes Sphincs.SphincsVerify.code 610 0x2110cc 0xd343fdd0 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w611 : WordOk verifyBytes Sphincs.SphincsVerify.code 611 0x2110d0 0xd2400a4b := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w612 : WordOk verifyBytes Sphincs.SphincsVerify.code 612 0x2110d4 0x521f0652 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w613 : WordOk verifyBytes Sphincs.SphincsVerify.code 613 0x2110d8 0x386d6a8d := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w614 : WordOk verifyBytes Sphincs.SphincsVerify.code 614 0x2110dc 0x121f05ce := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w615 : WordOk verifyBytes Sphincs.SphincsVerify.code 615 0x2110e0 0x91000d00 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w616 : WordOk verifyBytes Sphincs.SphincsVerify.code 616 0x2110e4 0x38706a90 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w617 : WordOk verifyBytes Sphincs.SphincsVerify.code 617 0x2110e8 0x9100110f := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w618 : WordOk verifyBytes Sphincs.SphincsVerify.code 618 0x2110ec 0x520009ce := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w619 : WordOk verifyBytes Sphincs.SphincsVerify.code 619 0x2110f0 0x1ad225b2 := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w620 : WordOk verifyBytes Sphincs.SphincsVerify.code 620 0x2110f4 0xd343fc01 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w621 : WordOk verifyBytes Sphincs.SphincsVerify.code 621 0x2110f8 0xd343fdf1 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w622 : WordOk verifyBytes Sphincs.SphincsVerify.code 622 0x2110fc 0x1acb25ad := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w623 : WordOk verifyBytes Sphincs.SphincsVerify.code 623 0x211100 0x1ace260e := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w624 : WordOk verifyBytes Sphincs.SphincsVerify.code 624 0x211104 0x0a200150 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w625 : WordOk verifyBytes Sphincs.SphincsVerify.code 625 0x211108 0x38616a80 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w626 : WordOk verifyBytes Sphincs.SphincsVerify.code 626 0x21110c 0x12000252 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w627 : WordOk verifyBytes Sphincs.SphincsVerify.code 627 0x211110 0x38716a91 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w628 : WordOk verifyBytes Sphincs.SphincsVerify.code 628 0x211114 0x331f01b2 := by
  word_ok (apply Encodes.bfm)

set_option maxRecDepth 100000 in
theorem verify_w629 : WordOk verifyBytes Sphincs.SphincsVerify.code 629 0x211118 0x531f01cd := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w630 : WordOk verifyBytes Sphincs.SphincsVerify.code 630 0x21111c 0x121f05ee := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w631 : WordOk verifyBytes Sphincs.SphincsVerify.code 631 0x211120 0x9100190c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w632 : WordOk verifyBytes Sphincs.SphincsVerify.code 632 0x211124 0x520009ce := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w633 : WordOk verifyBytes Sphincs.SphincsVerify.code 633 0x211128 0x1ad0240f := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w634 : WordOk verifyBytes Sphincs.SphincsVerify.code 634 0x21112c 0x91001510 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w635 : WordOk verifyBytes Sphincs.SphincsVerify.code 635 0x211130 0x1ace262e := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w636 : WordOk verifyBytes Sphincs.SphincsVerify.code 636 0x211134 0x2a1209ad := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w637 : WordOk verifyBytes Sphincs.SphincsVerify.code 637 0x211138 0xd343fe11 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w638 : WordOk verifyBytes Sphincs.SphincsVerify.code 638 0x21113c 0xd343fd80 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w639 : WordOk verifyBytes Sphincs.SphincsVerify.code 639 0x211140 0x121f058c := by
  word_ok (apply Encodes.and_imm _)

/-- Words 576 to 639. -/
theorem verify_words9 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 576 0x211044 0x940008e6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 577 0x211048 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 578 0x21104c 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 579 0x211050 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 580 0x211054 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 581 0x211058 0x9400093b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 582 0x21105c 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 583 0x211060 0xf0ffff61 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 584 0x211064 0x910d8c21 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 585 0x211068 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 586 0x21106c 0x52800022 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 587 0x211070 0x940008db ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 588 0x211074 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 589 0x211078 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 590 0x21107c 0x910c0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 591 0x211080 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 592 0x211084 0x94000930 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 593 0x211088 0x91400fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 594 0x21108c 0x914017eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 595 0x211090 0x914017f5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 596 0x211094 0x913b0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 597 0x211098 0x910c016b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 598 0x21109c 0x912042b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 599 0x2110a0 0xb9544129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 600 0x2110a4 0xb840316a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 601 0x2110a8 0xaa1f03e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 602 0x2110ac 0xb9053169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 603 0x2110b0 0x91400be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 604 0x2110b4 0xb80232aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 605 0x2110b8 0x91246129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 606 0x2110bc 0x528000ca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 607 0x2110c0 0xd343fd0d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 608 0x2110c4 0x9100090e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 609 0x2110c8 0x927f0512 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 610 0x2110cc 0xd343fdd0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 611 0x2110d0 0xd2400a4b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 612 0x2110d4 0x521f0652 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 613 0x2110d8 0x386d6a8d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 614 0x2110dc 0x121f05ce ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 615 0x2110e0 0x91000d00 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 616 0x2110e4 0x38706a90 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 617 0x2110e8 0x9100110f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 618 0x2110ec 0x520009ce ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 619 0x2110f0 0x1ad225b2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 620 0x2110f4 0xd343fc01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 621 0x2110f8 0xd343fdf1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 622 0x2110fc 0x1acb25ad ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 623 0x211100 0x1ace260e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 624 0x211104 0x0a200150 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 625 0x211108 0x38616a80 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 626 0x21110c 0x12000252 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 627 0x211110 0x38716a91 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 628 0x211114 0x331f01b2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 629 0x211118 0x531f01cd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 630 0x21111c 0x121f05ee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 631 0x211120 0x9100190c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 632 0x211124 0x520009ce ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 633 0x211128 0x1ad0240f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 634 0x21112c 0x91001510 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 635 0x211130 0x1ace262e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 636 0x211134 0x2a1209ad ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 637 0x211138 0xd343fe11 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 638 0x21113c 0xd343fd80 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 639 0x211140 0x121f058c :=
  ⟨verify_w576, verify_w577, verify_w578, verify_w579, verify_w580, verify_w581, verify_w582,
    verify_w583, verify_w584, verify_w585, verify_w586, verify_w587, verify_w588, verify_w589,
    verify_w590, verify_w591, verify_w592, verify_w593, verify_w594, verify_w595, verify_w596,
    verify_w597, verify_w598, verify_w599, verify_w600, verify_w601, verify_w602, verify_w603,
    verify_w604, verify_w605, verify_w606, verify_w607, verify_w608, verify_w609, verify_w610,
    verify_w611, verify_w612, verify_w613, verify_w614, verify_w615, verify_w616, verify_w617,
    verify_w618, verify_w619, verify_w620, verify_w621, verify_w622, verify_w623, verify_w624,
    verify_w625, verify_w626, verify_w627, verify_w628, verify_w629, verify_w630, verify_w631,
    verify_w632, verify_w633, verify_w634, verify_w635, verify_w636, verify_w637, verify_w638,
    verify_w639⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words9
