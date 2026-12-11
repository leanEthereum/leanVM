module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 768 to 831 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w768 : WordOk wotsBytes Sphincs.WotsLeaf.code 768 0x2142d8 0xf9067fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w769 : WordOk wotsBytes Sphincs.WotsLeaf.code 769 0x2142dc 0xf90683eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w770 : WordOk wotsBytes Sphincs.WotsLeaf.code 770 0x2142e0 0xf90687e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w771 : WordOk wotsBytes Sphincs.WotsLeaf.code 771 0x2142e4 0x97fffb1f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w772 : WordOk wotsBytes Sphincs.WotsLeaf.code 772 0x2142e8 0xf9464fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w773 : WordOk wotsBytes Sphincs.WotsLeaf.code 773 0x2142ec 0xf9464be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w774 : WordOk wotsBytes Sphincs.WotsLeaf.code 774 0x2142f0 0xf1000f9f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w775 : WordOk wotsBytes Sphincs.WotsLeaf.code 775 0x2142f4 0xf94647ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w776 : WordOk wotsBytes Sphincs.WotsLeaf.code 776 0x2142f8 0xa937a3a9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w777 : WordOk wotsBytes Sphincs.WotsLeaf.code 777 0x2142fc 0x92403d08 := by
  word_ok (apply Encodes.and_imm _)

set_option maxRecDepth 100000 in
theorem wots_w778 : WordOk wotsBytes Sphincs.WotsLeaf.code 778 0x214300 0xf9061fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w779 : WordOk wotsBytes Sphincs.WotsLeaf.code 779 0x214304 0xf90623e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w780 : WordOk wotsBytes Sphincs.WotsLeaf.code 780 0x214308 0x791893e8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w781 : WordOk wotsBytes Sphincs.WotsLeaf.code 781 0x21430c 0x54ffcfa1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w782 : WordOk wotsBytes Sphincs.WotsLeaf.code 782 0x214310 0x17fffe61 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w783 : WordOk wotsBytes Sphincs.WotsLeaf.code 783 0x214314 0xf940c3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w784 : WordOk wotsBytes Sphincs.WotsLeaf.code 784 0x214318 0x3900011f := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w785 : WordOk wotsBytes Sphincs.WotsLeaf.code 785 0x21431c 0x913783ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w786 : WordOk wotsBytes Sphincs.WotsLeaf.code 786 0x214320 0xa9454ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w787 : WordOk wotsBytes Sphincs.WotsLeaf.code 787 0x214324 0xa94457f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w788 : WordOk wotsBytes Sphincs.WotsLeaf.code 788 0x214328 0xa9435ff8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w789 : WordOk wotsBytes Sphincs.WotsLeaf.code 789 0x21432c 0xa94267fa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w790 : WordOk wotsBytes Sphincs.WotsLeaf.code 790 0x214330 0xa9416ffc := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w791 : WordOk wotsBytes Sphincs.WotsLeaf.code 791 0x214334 0xa8c67bfd := by
  word_ok (apply Encodes.ldp64 (some .Post))

set_option maxRecDepth 100000 in
theorem wots_w792 : WordOk wotsBytes Sphincs.WotsLeaf.code 792 0x214338 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

set_option maxRecDepth 100000 in
theorem wots_w793 : WordOk wotsBytes Sphincs.WotsLeaf.code 793 0x21433c 0x90000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem wots_w794 : WordOk wotsBytes Sphincs.WotsLeaf.code 794 0x214340 0x91184042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w795 : WordOk wotsBytes Sphincs.WotsLeaf.code 795 0x214344 0xaa1903e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w796 : WordOk wotsBytes Sphincs.WotsLeaf.code 796 0x214348 0x97fffaf1 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w797 : WordOk wotsBytes Sphincs.WotsLeaf.code 797 0x21434c 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w798 : WordOk wotsBytes Sphincs.WotsLeaf.code 798 0x214350 0x911c23e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w799 : WordOk wotsBytes Sphincs.WotsLeaf.code 799 0x214354 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w800 : WordOk wotsBytes Sphincs.WotsLeaf.code 800 0x214358 0x97fff0d5 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w801 : WordOk wotsBytes Sphincs.WotsLeaf.code 801 0x21435c 0xb9401fe8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w802 : WordOk wotsBytes Sphincs.WotsLeaf.code 802 0x214360 0x52800035 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w803 : WordOk wotsBytes Sphincs.WotsLeaf.code 803 0x214364 0x911c23e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w804 : WordOk wotsBytes Sphincs.WotsLeaf.code 804 0x214368 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w805 : WordOk wotsBytes Sphincs.WotsLeaf.code 805 0x21436c 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w806 : WordOk wotsBytes Sphincs.WotsLeaf.code 806 0x214370 0x393247f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w807 : WordOk wotsBytes Sphincs.WotsLeaf.code 807 0x214374 0x393223e8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w808 : WordOk wotsBytes Sphincs.WotsLeaf.code 808 0x214378 0xf9400be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w809 : WordOk wotsBytes Sphincs.WotsLeaf.code 809 0x21437c 0xf802635f := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w810 : WordOk wotsBytes Sphincs.WotsLeaf.code 810 0x214380 0xf8019348 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w811 : WordOk wotsBytes Sphincs.WotsLeaf.code 811 0x214384 0xb9400fe8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w812 : WordOk wotsBytes Sphincs.WotsLeaf.code 812 0x214388 0xb8022348 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem wots_w813 : WordOk wotsBytes Sphincs.WotsLeaf.code 813 0x21438c 0x97fff0db := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w814 : WordOk wotsBytes Sphincs.WotsLeaf.code 814 0x214390 0x911c23e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w815 : WordOk wotsBytes Sphincs.WotsLeaf.code 815 0x214394 0xaa1403e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w816 : WordOk wotsBytes Sphincs.WotsLeaf.code 816 0x214398 0x52800242 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w817 : WordOk wotsBytes Sphincs.WotsLeaf.code 817 0x21439c 0x97fffc10 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w818 : WordOk wotsBytes Sphincs.WotsLeaf.code 818 0x2143a0 0x911c23e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w819 : WordOk wotsBytes Sphincs.WotsLeaf.code 819 0x2143a4 0x913223e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w820 : WordOk wotsBytes Sphincs.WotsLeaf.code 820 0x2143a8 0x528002c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w821 : WordOk wotsBytes Sphincs.WotsLeaf.code 821 0x2143ac 0x97fffc0c := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w822 : WordOk wotsBytes Sphincs.WotsLeaf.code 822 0x2143b0 0x911c23e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w823 : WordOk wotsBytes Sphincs.WotsLeaf.code 823 0x2143b4 0x9107e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w824 : WordOk wotsBytes Sphincs.WotsLeaf.code 824 0x2143b8 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w825 : WordOk wotsBytes Sphincs.WotsLeaf.code 825 0x2143bc 0x97fffc08 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w826 : WordOk wotsBytes Sphincs.WotsLeaf.code 826 0x2143c0 0x913063e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w827 : WordOk wotsBytes Sphincs.WotsLeaf.code 827 0x2143c4 0x911c23e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w828 : WordOk wotsBytes Sphincs.WotsLeaf.code 828 0x2143c8 0x97fffc5f := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w829 : WordOk wotsBytes Sphincs.WotsLeaf.code 829 0x2143cc 0xa95d27e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w830 : WordOk wotsBytes Sphincs.WotsLeaf.code 830 0x2143d0 0xf940fbec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w831 : WordOk wotsBytes Sphincs.WotsLeaf.code 831 0x2143d4 0xa95e2fea := by
  word_ok (apply Encodes.ldp64 none)

/-- Words 768 to 831. -/
theorem wots_words12 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 768 0x2142d8 0xf9067fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 769 0x2142dc 0xf90683eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 770 0x2142e0 0xf90687e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 771 0x2142e4 0x97fffb1f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 772 0x2142e8 0xf9464fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 773 0x2142ec 0xf9464be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 774 0x2142f0 0xf1000f9f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 775 0x2142f4 0xf94647ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 776 0x2142f8 0xa937a3a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 777 0x2142fc 0x92403d08 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 778 0x214300 0xf9061fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 779 0x214304 0xf90623e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 780 0x214308 0x791893e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 781 0x21430c 0x54ffcfa1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 782 0x214310 0x17fffe61 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 783 0x214314 0xf940c3e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 784 0x214318 0x3900011f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 785 0x21431c 0x913783ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 786 0x214320 0xa9454ff4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 787 0x214324 0xa94457f6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 788 0x214328 0xa9435ff8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 789 0x21432c 0xa94267fa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 790 0x214330 0xa9416ffc ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 791 0x214334 0xa8c67bfd ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 792 0x214338 0xd65f03c0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 793 0x21433c 0x90000082 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 794 0x214340 0x91184042 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 795 0x214344 0xaa1903e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 796 0x214348 0x97fffaf1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 797 0x21434c 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 798 0x214350 0x911c23e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 799 0x214354 0x5280a202 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 800 0x214358 0x97fff0d5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 801 0x21435c 0xb9401fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 802 0x214360 0x52800035 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 803 0x214364 0x911c23e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 804 0x214368 0x2a1f03e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 805 0x21436c 0x52802b02 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 806 0x214370 0x393247f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 807 0x214374 0x393223e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 808 0x214378 0xf9400be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 809 0x21437c 0xf802635f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 810 0x214380 0xf8019348 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 811 0x214384 0xb9400fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 812 0x214388 0xb8022348 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 813 0x21438c 0x97fff0db ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 814 0x214390 0x911c23e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 815 0x214394 0xaa1403e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 816 0x214398 0x52800242 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 817 0x21439c 0x97fffc10 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 818 0x2143a0 0x911c23e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 819 0x2143a4 0x913223e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 820 0x2143a8 0x528002c2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 821 0x2143ac 0x97fffc0c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 822 0x2143b0 0x911c23e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 823 0x2143b4 0x9107e3e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 824 0x2143b8 0x5280a202 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 825 0x2143bc 0x97fffc08 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 826 0x2143c0 0x913063e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 827 0x2143c4 0x911c23e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 828 0x2143c8 0x97fffc5f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 829 0x2143cc 0xa95d27e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 830 0x2143d0 0xf940fbec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 831 0x2143d4 0xa95e2fea :=
  ⟨wots_w768, wots_w769, wots_w770, wots_w771, wots_w772, wots_w773, wots_w774, wots_w775,
    wots_w776, wots_w777, wots_w778, wots_w779, wots_w780, wots_w781, wots_w782, wots_w783,
    wots_w784, wots_w785, wots_w786, wots_w787, wots_w788, wots_w789, wots_w790, wots_w791,
    wots_w792, wots_w793, wots_w794, wots_w795, wots_w796, wots_w797, wots_w798, wots_w799,
    wots_w800, wots_w801, wots_w802, wots_w803, wots_w804, wots_w805, wots_w806, wots_w807,
    wots_w808, wots_w809, wots_w810, wots_w811, wots_w812, wots_w813, wots_w814, wots_w815,
    wots_w816, wots_w817, wots_w818, wots_w819, wots_w820, wots_w821, wots_w822, wots_w823,
    wots_w824, wots_w825, wots_w826, wots_w827, wots_w828, wots_w829, wots_w830, wots_w831⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words12
