module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 640 to 703 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w640 : WordOk verifyBytes Sphincs.SphincsVerify.code 640 0x211144 0x531f01ce := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w641 : WordOk verifyBytes Sphincs.SphincsVerify.code 641 0x211148 0x330001ed := by
  word_ok (apply Encodes.bfm)

set_option maxRecDepth 100000 in
theorem verify_w642 : WordOk verifyBytes Sphincs.SphincsVerify.code 642 0x21114c 0x0a300150 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w643 : WordOk verifyBytes Sphincs.SphincsVerify.code 643 0x211150 0x38716a91 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w644 : WordOk verifyBytes Sphincs.SphincsVerify.code 644 0x211154 0x38606a8f := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w645 : WordOk verifyBytes Sphincs.SphincsVerify.code 645 0x211158 0x91001d00 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w646 : WordOk verifyBytes Sphincs.SphincsVerify.code 646 0x21115c 0x5200098c := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem verify_w647 : WordOk verifyBytes Sphincs.SphincsVerify.code 647 0x211160 0xd343fc01 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w648 : WordOk verifyBytes Sphincs.SphincsVerify.code 648 0x211164 0x2a0d09cd := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w649 : WordOk verifyBytes Sphincs.SphincsVerify.code 649 0x211168 0x1ad0262e := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w650 : WordOk verifyBytes Sphincs.SphincsVerify.code 650 0x21116c 0x1acc25ec := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w651 : WordOk verifyBytes Sphincs.SphincsVerify.code 651 0x211170 0x91002112 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w652 : WordOk verifyBytes Sphincs.SphincsVerify.code 652 0x211174 0x38616a91 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w653 : WordOk verifyBytes Sphincs.SphincsVerify.code 653 0x211178 0xd343fe4f := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w654 : WordOk verifyBytes Sphincs.SphincsVerify.code 654 0x21117c 0x91002510 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w655 : WordOk verifyBytes Sphincs.SphincsVerify.code 655 0x211180 0x330001cd := by
  word_ok (apply Encodes.bfm)

set_option maxRecDepth 100000 in
theorem verify_w656 : WordOk verifyBytes Sphincs.SphincsVerify.code 656 0x211184 0x531e018c := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w657 : WordOk verifyBytes Sphincs.SphincsVerify.code 657 0x211188 0x0a20014e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w658 : WordOk verifyBytes Sphincs.SphincsVerify.code 658 0x21118c 0xd343fe12 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w659 : WordOk verifyBytes Sphincs.SphincsVerify.code 659 0x211190 0x1ace262e := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w660 : WordOk verifyBytes Sphincs.SphincsVerify.code 660 0x211194 0x2a3003f0 := by
  word_ok (apply Encodes.orn_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w661 : WordOk verifyBytes Sphincs.SphincsVerify.code 661 0x211198 0x2a0d0d8c := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w662 : WordOk verifyBytes Sphincs.SphincsVerify.code 662 0x21119c 0x386f6a8d := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w663 : WordOk verifyBytes Sphincs.SphincsVerify.code 663 0x2111a0 0x91002908 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w664 : WordOk verifyBytes Sphincs.SphincsVerify.code 664 0x2111a4 0x531f01ce := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w665 : WordOk verifyBytes Sphincs.SphincsVerify.code 665 0x2111a8 0x38726a8f := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem verify_w666 : WordOk verifyBytes Sphincs.SphincsVerify.code 666 0x2111ac 0xf104611f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w667 : WordOk verifyBytes Sphincs.SphincsVerify.code 667 0x2111b0 0x927e1d8c := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w668 : WordOk verifyBytes Sphincs.SphincsVerify.code 668 0x2111b4 0x9acb25ab := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w669 : WordOk verifyBytes Sphincs.SphincsVerify.code 669 0x2111b8 0x927f060d := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w670 : WordOk verifyBytes Sphincs.SphincsVerify.code 670 0x2111bc 0xaa0e018c := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w671 : WordOk verifyBytes Sphincs.SphincsVerify.code 671 0x2111c0 0x9acd25ed := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w672 : WordOk verifyBytes Sphincs.SphincsVerify.code 672 0x2111c4 0xb340016c := by
  word_ok (apply Encodes.bfm)

set_option maxRecDepth 100000 in
theorem verify_w673 : WordOk verifyBytes Sphincs.SphincsVerify.code 673 0x2111c8 0x924001ab := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w674 : WordOk verifyBytes Sphincs.SphincsVerify.code 674 0x2111cc 0xaa0c056b := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w675 : WordOk verifyBytes Sphincs.SphincsVerify.code 675 0x2111d0 0xf800852b := by
  word_ok (apply Encodes.str64_post)

set_option maxRecDepth 100000 in
theorem verify_w676 : WordOk verifyBytes Sphincs.SphincsVerify.code 676 0x2111d4 0x54fff761 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w677 : WordOk verifyBytes Sphincs.SphincsVerify.code 677 0x2111d8 0x394092a8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w678 : WordOk verifyBytes Sphincs.SphincsVerify.code 678 0x2111dc 0x39408ea9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w679 : WordOk verifyBytes Sphincs.SphincsVerify.code 679 0x2111e0 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w680 : WordOk verifyBytes Sphincs.SphincsVerify.code 680 0x2111e4 0x394096aa := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w681 : WordOk verifyBytes Sphincs.SphincsVerify.code 681 0x2111e8 0x39409ab6 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w682 : WordOk verifyBytes Sphincs.SphincsVerify.code 682 0x2111ec 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w683 : WordOk verifyBytes Sphincs.SphincsVerify.code 683 0x2111f0 0xd378dd08 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w684 : WordOk verifyBytes Sphincs.SphincsVerify.code 684 0x2111f4 0x52801c02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w685 : WordOk verifyBytes Sphincs.SphincsVerify.code 685 0x2111f8 0x91400bf3 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w686 : WordOk verifyBytes Sphincs.SphincsVerify.code 686 0x2111fc 0x91246273 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w687 : WordOk verifyBytes Sphincs.SphincsVerify.code 687 0x211200 0xaa094108 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w688 : WordOk verifyBytes Sphincs.SphincsVerify.code 688 0x211204 0xaa1603e9 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w689 : WordOk verifyBytes Sphincs.SphincsVerify.code 689 0x211208 0xaa0a0108 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w690 : WordOk verifyBytes Sphincs.SphincsVerify.code 690 0x21120c 0xd378dd14 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w691 : WordOk verifyBytes Sphincs.SphincsVerify.code 691 0x211210 0xb3784509 := by
  word_ok (apply Encodes.bfm)

set_option maxRecDepth 100000 in
theorem verify_w692 : WordOk verifyBytes Sphincs.SphincsVerify.code 692 0x211214 0x914017e8 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w693 : WordOk verifyBytes Sphincs.SphincsVerify.code 693 0x211218 0x91348108 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w694 : WordOk verifyBytes Sphincs.SphincsVerify.code 694 0x21121c 0x91002118 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w695 : WordOk verifyBytes Sphincs.SphincsVerify.code 695 0x211220 0x92784688 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem verify_w696 : WordOk verifyBytes Sphincs.SphincsVerify.code 696 0x211224 0xf92e93e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w697 : WordOk verifyBytes Sphincs.SphincsVerify.code 697 0x211228 0xaa1803e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w698 : WordOk verifyBytes Sphincs.SphincsVerify.code 698 0x21122c 0xf90007e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w699 : WordOk verifyBytes Sphincs.SphincsVerify.code 699 0x211230 0x97fffd1f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w700 : WordOk verifyBytes Sphincs.SphincsVerify.code 700 0x211234 0xd3486688 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w701 : WordOk verifyBytes Sphincs.SphincsVerify.code 701 0x211238 0x53081eda := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w702 : WordOk verifyBytes Sphincs.SphincsVerify.code 702 0x21123c 0xaa1f03fc := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w703 : WordOk verifyBytes Sphincs.SphincsVerify.code 703 0x211240 0xf90003f4 := by
  word_ok (apply Encodes.str64_uimm)

/-- Words 640 to 703. -/
theorem verify_words10 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 640 0x211144 0x531f01ce ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 641 0x211148 0x330001ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 642 0x21114c 0x0a300150 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 643 0x211150 0x38716a91 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 644 0x211154 0x38606a8f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 645 0x211158 0x91001d00 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 646 0x21115c 0x5200098c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 647 0x211160 0xd343fc01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 648 0x211164 0x2a0d09cd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 649 0x211168 0x1ad0262e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 650 0x21116c 0x1acc25ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 651 0x211170 0x91002112 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 652 0x211174 0x38616a91 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 653 0x211178 0xd343fe4f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 654 0x21117c 0x91002510 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 655 0x211180 0x330001cd ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 656 0x211184 0x531e018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 657 0x211188 0x0a20014e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 658 0x21118c 0xd343fe12 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 659 0x211190 0x1ace262e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 660 0x211194 0x2a3003f0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 661 0x211198 0x2a0d0d8c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 662 0x21119c 0x386f6a8d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 663 0x2111a0 0x91002908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 664 0x2111a4 0x531f01ce ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 665 0x2111a8 0x38726a8f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 666 0x2111ac 0xf104611f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 667 0x2111b0 0x927e1d8c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 668 0x2111b4 0x9acb25ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 669 0x2111b8 0x927f060d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 670 0x2111bc 0xaa0e018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 671 0x2111c0 0x9acd25ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 672 0x2111c4 0xb340016c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 673 0x2111c8 0x924001ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 674 0x2111cc 0xaa0c056b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 675 0x2111d0 0xf800852b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 676 0x2111d4 0x54fff761 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 677 0x2111d8 0x394092a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 678 0x2111dc 0x39408ea9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 679 0x2111e0 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 680 0x2111e4 0x394096aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 681 0x2111e8 0x39409ab6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 682 0x2111ec 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 683 0x2111f0 0xd378dd08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 684 0x2111f4 0x52801c02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 685 0x2111f8 0x91400bf3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 686 0x2111fc 0x91246273 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 687 0x211200 0xaa094108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 688 0x211204 0xaa1603e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 689 0x211208 0xaa0a0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 690 0x21120c 0xd378dd14 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 691 0x211210 0xb3784509 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 692 0x211214 0x914017e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 693 0x211218 0x91348108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 694 0x21121c 0x91002118 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 695 0x211220 0x92784688 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 696 0x211224 0xf92e93e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 697 0x211228 0xaa1803e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 698 0x21122c 0xf90007e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 699 0x211230 0x97fffd1f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 700 0x211234 0xd3486688 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 701 0x211238 0x53081eda ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 702 0x21123c 0xaa1f03fc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 703 0x211240 0xf90003f4 :=
  ⟨verify_w640, verify_w641, verify_w642, verify_w643, verify_w644, verify_w645, verify_w646,
    verify_w647, verify_w648, verify_w649, verify_w650, verify_w651, verify_w652, verify_w653,
    verify_w654, verify_w655, verify_w656, verify_w657, verify_w658, verify_w659, verify_w660,
    verify_w661, verify_w662, verify_w663, verify_w664, verify_w665, verify_w666, verify_w667,
    verify_w668, verify_w669, verify_w670, verify_w671, verify_w672, verify_w673, verify_w674,
    verify_w675, verify_w676, verify_w677, verify_w678, verify_w679, verify_w680, verify_w681,
    verify_w682, verify_w683, verify_w684, verify_w685, verify_w686, verify_w687, verify_w688,
    verify_w689, verify_w690, verify_w691, verify_w692, verify_w693, verify_w694, verify_w695,
    verify_w696, verify_w697, verify_w698, verify_w699, verify_w700, verify_w701, verify_w702,
    verify_w703⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words10
