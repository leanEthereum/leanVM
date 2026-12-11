module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 768 to 831 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w768 : WordOk verifyBytes Sphincs.SphincsVerify.code 768 0x211344 0xf926ffea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w769 : WordOk verifyBytes Sphincs.SphincsVerify.code 769 0x211348 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w770 : WordOk verifyBytes Sphincs.SphincsVerify.code 770 0x21134c 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w771 : WordOk verifyBytes Sphincs.SphincsVerify.code 771 0x211350 0x9a880189 := by
  word_ok (apply Encodes.csel .EQ)

set_option maxRecDepth 100000 in
theorem verify_w772 : WordOk verifyBytes Sphincs.SphincsVerify.code 772 0x211354 0x9a8c0108 := by
  word_ok (apply Encodes.csel .EQ)

set_option maxRecDepth 100000 in
theorem verify_w773 : WordOk verifyBytes Sphincs.SphincsVerify.code 773 0x211358 0x390001bf := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w774 : WordOk verifyBytes Sphincs.SphincsVerify.code 774 0x21135c 0xa9402d2a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w775 : WordOk verifyBytes Sphincs.SphincsVerify.code 775 0x211360 0x79402129 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w776 : WordOk verifyBytes Sphincs.SphincsVerify.code 776 0x211364 0xaa1c03fb := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w777 : WordOk verifyBytes Sphincs.SphincsVerify.code 777 0x211368 0xb800a1ba := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w778 : WordOk verifyBytes Sphincs.SphincsVerify.code 778 0x21136c 0x791461a9 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w779 : WordOk verifyBytes Sphincs.SphincsVerify.code 779 0x211370 0xf92473ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w780 : WordOk verifyBytes Sphincs.SphincsVerify.code 780 0x211374 0xa940250a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w781 : WordOk verifyBytes Sphincs.SphincsVerify.code 781 0x211378 0xf92477eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w782 : WordOk verifyBytes Sphincs.SphincsVerify.code 782 0x21137c 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w783 : WordOk verifyBytes Sphincs.SphincsVerify.code 783 0x211380 0x914013eb := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w784 : WordOk verifyBytes Sphincs.SphincsVerify.code 784 0x211384 0x9123816b := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w785 : WordOk verifyBytes Sphincs.SphincsVerify.code 785 0x211388 0xf801a169 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w786 : WordOk verifyBytes Sphincs.SphincsVerify.code 786 0x21138c 0x9ad82669 := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem verify_w787 : WordOk verifyBytes Sphincs.SphincsVerify.code 787 0x211390 0x78022168 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w788 : WordOk verifyBytes Sphincs.SphincsVerify.code 788 0x211394 0x52800128 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w789 : WordOk verifyBytes Sphincs.SphincsVerify.code 789 0x211398 0x4b180108 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w790 : WordOk verifyBytes Sphincs.SphincsVerify.code 790 0x21139c 0xf801216a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w791 : WordOk verifyBytes Sphincs.SphincsVerify.code 791 0x2113a0 0xd341fd29 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem verify_w792 : WordOk verifyBytes Sphincs.SphincsVerify.code 792 0x2113a4 0x1ac82388 := by
  word_ok (apply Encodes.lslv)

set_option maxRecDepth 100000 in
theorem verify_w793 : WordOk verifyBytes Sphincs.SphincsVerify.code 793 0x2113a8 0xf9401bea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w794 : WordOk verifyBytes Sphincs.SphincsVerify.code 794 0x2113ac 0x5280006b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w795 : WordOk verifyBytes Sphincs.SphincsVerify.code 795 0x2113b0 0x390025ab := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w796 : WordOk verifyBytes Sphincs.SphincsVerify.code 796 0x2113b4 0x2a1a03fc := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w797 : WordOk verifyBytes Sphincs.SphincsVerify.code 797 0x2113b8 0xf80011aa := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w798 : WordOk verifyBytes Sphincs.SphincsVerify.code 798 0x2113bc 0x1100070a := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w799 : WordOk verifyBytes Sphincs.SphincsVerify.code 799 0x2113c0 0x2a090108 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w800 : WordOk verifyBytes Sphincs.SphincsVerify.code 800 0x2113c4 0x5ac00949 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w801 : WordOk verifyBytes Sphincs.SphincsVerify.code 801 0x2113c8 0x5ac00908 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w802 : WordOk verifyBytes Sphincs.SphincsVerify.code 802 0x2113cc 0xb800e1a9 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w803 : WordOk verifyBytes Sphincs.SphincsVerify.code 803 0x2113d0 0xb80121a8 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w804 : WordOk verifyBytes Sphincs.SphincsVerify.code 804 0x2113d4 0x97fffcc9 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w805 : WordOk verifyBytes Sphincs.SphincsVerify.code 805 0x2113d8 0xf95537ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w806 : WordOk verifyBytes Sphincs.SphincsVerify.code 806 0x2113dc 0xa943a7e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w807 : WordOk verifyBytes Sphincs.SphincsVerify.code 807 0x2113e0 0x794093eb := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w808 : WordOk verifyBytes Sphincs.SphincsVerify.code 808 0x2113e4 0x91004957 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w809 : WordOk verifyBytes Sphincs.SphincsVerify.code 809 0x2113e8 0xf10222ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w810 : WordOk verifyBytes Sphincs.SphincsVerify.code 810 0x2113ec 0xa9002688 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w811 : WordOk verifyBytes Sphincs.SphincsVerify.code 811 0x2113f0 0x7900228b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w812 : WordOk verifyBytes Sphincs.SphincsVerify.code 812 0x2113f4 0xf91537f7 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w813 : WordOk verifyBytes Sphincs.SphincsVerify.code 813 0x2113f8 0x54000941 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w814 : WordOk verifyBytes Sphincs.SphincsVerify.code 814 0x2113fc 0xf954f3e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w815 : WordOk verifyBytes Sphincs.SphincsVerify.code 815 0x211400 0xf9548fee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w816 : WordOk verifyBytes Sphincs.SphincsVerify.code 816 0x211404 0xf954f7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w817 : WordOk verifyBytes Sphincs.SphincsVerify.code 817 0x211408 0xf95493ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w818 : WordOk verifyBytes Sphincs.SphincsVerify.code 818 0x21140c 0xf954fbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w819 : WordOk verifyBytes Sphincs.SphincsVerify.code 819 0x211410 0xf954fff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w820 : WordOk verifyBytes Sphincs.SphincsVerify.code 820 0x211414 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w821 : WordOk verifyBytes Sphincs.SphincsVerify.code 821 0x211418 0xf9549bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w822 : WordOk verifyBytes Sphincs.SphincsVerify.code 822 0x21141c 0xf95503ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w823 : WordOk verifyBytes Sphincs.SphincsVerify.code 823 0x211420 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w824 : WordOk verifyBytes Sphincs.SphincsVerify.code 824 0x211424 0xf9148fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w825 : WordOk verifyBytes Sphincs.SphincsVerify.code 825 0x211428 0xf95497e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w826 : WordOk verifyBytes Sphincs.SphincsVerify.code 826 0x21142c 0xf91493ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w827 : WordOk verifyBytes Sphincs.SphincsVerify.code 827 0x211430 0xf9549fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w828 : WordOk verifyBytes Sphincs.SphincsVerify.code 828 0x211434 0xf95507ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w829 : WordOk verifyBytes Sphincs.SphincsVerify.code 829 0x211438 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w830 : WordOk verifyBytes Sphincs.SphincsVerify.code 830 0x21143c 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w831 : WordOk verifyBytes Sphincs.SphincsVerify.code 831 0x211440 0xf9550beb := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 768 to 831. -/
theorem verify_words12 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 768 0x211344 0xf926ffea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 769 0x211348 0x2a1f03e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 770 0x21134c 0x52802b02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 771 0x211350 0x9a880189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 772 0x211354 0x9a8c0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 773 0x211358 0x390001bf ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 774 0x21135c 0xa9402d2a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 775 0x211360 0x79402129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 776 0x211364 0xaa1c03fb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 777 0x211368 0xb800a1ba ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 778 0x21136c 0x791461a9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 779 0x211370 0xf92473ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 780 0x211374 0xa940250a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 781 0x211378 0xf92477eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 782 0x21137c 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 783 0x211380 0x914013eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 784 0x211384 0x9123816b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 785 0x211388 0xf801a169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 786 0x21138c 0x9ad82669 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 787 0x211390 0x78022168 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 788 0x211394 0x52800128 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 789 0x211398 0x4b180108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 790 0x21139c 0xf801216a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 791 0x2113a0 0xd341fd29 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 792 0x2113a4 0x1ac82388 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 793 0x2113a8 0xf9401bea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 794 0x2113ac 0x5280006b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 795 0x2113b0 0x390025ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 796 0x2113b4 0x2a1a03fc ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 797 0x2113b8 0xf80011aa ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 798 0x2113bc 0x1100070a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 799 0x2113c0 0x2a090108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 800 0x2113c4 0x5ac00949 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 801 0x2113c8 0x5ac00908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 802 0x2113cc 0xb800e1a9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 803 0x2113d0 0xb80121a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 804 0x2113d4 0x97fffcc9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 805 0x2113d8 0xf95537ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 806 0x2113dc 0xa943a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 807 0x2113e0 0x794093eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 808 0x2113e4 0x91004957 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 809 0x2113e8 0xf10222ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 810 0x2113ec 0xa9002688 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 811 0x2113f0 0x7900228b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 812 0x2113f4 0xf91537f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 813 0x2113f8 0x54000941 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 814 0x2113fc 0xf954f3e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 815 0x211400 0xf9548fee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 816 0x211404 0xf954f7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 817 0x211408 0xf95493ef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 818 0x21140c 0xf954fbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 819 0x211410 0xf954fff0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 820 0x211414 0xca0901c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 821 0x211418 0xf9549bee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 822 0x21141c 0xf95503ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 823 0x211420 0xca0a01ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 824 0x211424 0xf9148fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 825 0x211428 0xf95497e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 826 0x21142c 0xf91493ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 827 0x211430 0xf9549fea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 828 0x211434 0xf95507ed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 829 0x211438 0xca080128 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 830 0x21143c 0xca1001c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 831 0x211440 0xf9550beb :=
  ⟨verify_w768, verify_w769, verify_w770, verify_w771, verify_w772, verify_w773, verify_w774,
    verify_w775, verify_w776, verify_w777, verify_w778, verify_w779, verify_w780, verify_w781,
    verify_w782, verify_w783, verify_w784, verify_w785, verify_w786, verify_w787, verify_w788,
    verify_w789, verify_w790, verify_w791, verify_w792, verify_w793, verify_w794, verify_w795,
    verify_w796, verify_w797, verify_w798, verify_w799, verify_w800, verify_w801, verify_w802,
    verify_w803, verify_w804, verify_w805, verify_w806, verify_w807, verify_w808, verify_w809,
    verify_w810, verify_w811, verify_w812, verify_w813, verify_w814, verify_w815, verify_w816,
    verify_w817, verify_w818, verify_w819, verify_w820, verify_w821, verify_w822, verify_w823,
    verify_w824, verify_w825, verify_w826, verify_w827, verify_w828, verify_w829, verify_w830,
    verify_w831⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words12
