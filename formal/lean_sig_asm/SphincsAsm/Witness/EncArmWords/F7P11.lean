module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 704 to 767 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w704 : WordOk wotsBytes Sphincs.WotsLeaf.code 704 0x2141d8 0xf9464be0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w705 : WordOk wotsBytes Sphincs.WotsLeaf.code 705 0x2141dc 0x38796928 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem wots_w706 : WordOk wotsBytes Sphincs.WotsLeaf.code 706 0x2141e0 0x52000108 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem wots_w707 : WordOk wotsBytes Sphincs.WotsLeaf.code 707 0x2141e4 0x38396928 := by
  word_ok (apply Encodes.strb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem wots_w708 : WordOk wotsBytes Sphincs.WotsLeaf.code 708 0x2141e8 0xa9772faa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w709 : WordOk wotsBytes Sphincs.WotsLeaf.code 709 0x2141ec 0xf94647e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w710 : WordOk wotsBytes Sphincs.WotsLeaf.code 710 0x2141f0 0xa97837ac := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w711 : WordOk wotsBytes Sphincs.WotsLeaf.code 711 0x2141f4 0x385f73a9 := by
  word_ok (apply Encodes.ldurb)

set_option maxRecDepth 100000 in
theorem wots_w712 : WordOk wotsBytes Sphincs.WotsLeaf.code 712 0x2141f8 0xa9793fae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w713 : WordOk wotsBytes Sphincs.WotsLeaf.code 713 0x2141fc 0xf85c03a1 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem wots_w714 : WordOk wotsBytes Sphincs.WotsLeaf.code 714 0x214200 0xca0a0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w715 : WordOk wotsBytes Sphincs.WotsLeaf.code 715 0x214204 0xf9464fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w716 : WordOk wotsBytes Sphincs.WotsLeaf.code 716 0x214208 0xca0b000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w717 : WordOk wotsBytes Sphincs.WotsLeaf.code 717 0x21420c 0xf90647e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w718 : WordOk wotsBytes Sphincs.WotsLeaf.code 718 0x214210 0xa97a47b0 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w719 : WordOk wotsBytes Sphincs.WotsLeaf.code 719 0x214214 0xca0c0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w720 : WordOk wotsBytes Sphincs.WotsLeaf.code 720 0x214218 0xf94657ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w721 : WordOk wotsBytes Sphincs.WotsLeaf.code 721 0x21421c 0xf94653e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w722 : WordOk wotsBytes Sphincs.WotsLeaf.code 722 0x214220 0xf9064fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w723 : WordOk wotsBytes Sphincs.WotsLeaf.code 723 0x214224 0x52190129 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem wots_w724 : WordOk wotsBytes Sphincs.WotsLeaf.code 724 0x214228 0xf9465bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w725 : WordOk wotsBytes Sphincs.WotsLeaf.code 725 0x21422c 0xca0e0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w726 : WordOk wotsBytes Sphincs.WotsLeaf.code 726 0x214230 0xf9465fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w727 : WordOk wotsBytes Sphincs.WotsLeaf.code 727 0x214234 0x381f73a9 := by
  word_ok (apply Encodes.sturb)

set_option maxRecDepth 100000 in
theorem wots_w728 : WordOk wotsBytes Sphincs.WotsLeaf.code 728 0x214238 0xa97b4ba9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w729 : WordOk wotsBytes Sphincs.WotsLeaf.code 729 0x21423c 0xf9064beb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w730 : WordOk wotsBytes Sphincs.WotsLeaf.code 730 0x214240 0xca0d000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w731 : WordOk wotsBytes Sphincs.WotsLeaf.code 731 0x214244 0xf90657e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w732 : WordOk wotsBytes Sphincs.WotsLeaf.code 732 0x214248 0xca100148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w733 : WordOk wotsBytes Sphincs.WotsLeaf.code 733 0x21424c 0xf90653eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w734 : WordOk wotsBytes Sphincs.WotsLeaf.code 734 0x214250 0xca0f018b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w735 : WordOk wotsBytes Sphincs.WotsLeaf.code 735 0x214254 0xf94663ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w736 : WordOk wotsBytes Sphincs.WotsLeaf.code 736 0x214258 0xf9466bea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w737 : WordOk wotsBytes Sphincs.WotsLeaf.code 737 0x21425c 0xf9065fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w738 : WordOk wotsBytes Sphincs.WotsLeaf.code 738 0x214260 0xf94667ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w739 : WordOk wotsBytes Sphincs.WotsLeaf.code 739 0x214264 0xa97ca3ae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w740 : WordOk wotsBytes Sphincs.WotsLeaf.code 740 0x214268 0xf9065beb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w741 : WordOk wotsBytes Sphincs.WotsLeaf.code 741 0x21426c 0xf94673eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w742 : WordOk wotsBytes Sphincs.WotsLeaf.code 742 0x214270 0xca11018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w743 : WordOk wotsBytes Sphincs.WotsLeaf.code 743 0x214274 0xca12014a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w744 : WordOk wotsBytes Sphincs.WotsLeaf.code 744 0x214278 0xca0901a9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w745 : WordOk wotsBytes Sphincs.WotsLeaf.code 745 0x21427c 0xf9466fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w746 : WordOk wotsBytes Sphincs.WotsLeaf.code 746 0x214280 0xf90663ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w747 : WordOk wotsBytes Sphincs.WotsLeaf.code 747 0x214284 0xf94677ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w748 : WordOk wotsBytes Sphincs.WotsLeaf.code 748 0x214288 0xca0e016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w749 : WordOk wotsBytes Sphincs.WotsLeaf.code 749 0x21428c 0xf9066bea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w750 : WordOk wotsBytes Sphincs.WotsLeaf.code 750 0x214290 0xa97dabae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w751 : WordOk wotsBytes Sphincs.WotsLeaf.code 751 0x214294 0xf90667e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w752 : WordOk wotsBytes Sphincs.WotsLeaf.code 752 0x214298 0xf9467be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w753 : WordOk wotsBytes Sphincs.WotsLeaf.code 753 0x21429c 0xca0101ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w754 : WordOk wotsBytes Sphincs.WotsLeaf.code 754 0x2142a0 0xca080188 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w755 : WordOk wotsBytes Sphincs.WotsLeaf.code 755 0x2142a4 0xf9066fed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w756 : WordOk wotsBytes Sphincs.WotsLeaf.code 756 0x2142a8 0xf9467fec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w757 : WordOk wotsBytes Sphincs.WotsLeaf.code 757 0x2142ac 0x913223e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w758 : WordOk wotsBytes Sphincs.WotsLeaf.code 758 0x2142b0 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w759 : WordOk wotsBytes Sphincs.WotsLeaf.code 759 0x2142b4 0xf90677e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w760 : WordOk wotsBytes Sphincs.WotsLeaf.code 760 0x2142b8 0xa97ea3ad := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w761 : WordOk wotsBytes Sphincs.WotsLeaf.code 761 0x2142bc 0xf90673eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w762 : WordOk wotsBytes Sphincs.WotsLeaf.code 762 0x2142c0 0xf94683eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w763 : WordOk wotsBytes Sphincs.WotsLeaf.code 763 0x2142c4 0xf9067be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w764 : WordOk wotsBytes Sphincs.WotsLeaf.code 764 0x2142c8 0xf94687e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w765 : WordOk wotsBytes Sphincs.WotsLeaf.code 765 0x2142cc 0xca0a018a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w766 : WordOk wotsBytes Sphincs.WotsLeaf.code 766 0x2142d0 0xca0d016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w767 : WordOk wotsBytes Sphincs.WotsLeaf.code 767 0x2142d4 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

/-- Words 704 to 767. -/
theorem wots_words11 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 704 0x2141d8 0xf9464be0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 705 0x2141dc 0x38796928 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 706 0x2141e0 0x52000108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 707 0x2141e4 0x38396928 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 708 0x2141e8 0xa9772faa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 709 0x2141ec 0xf94647e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 710 0x2141f0 0xa97837ac ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 711 0x2141f4 0x385f73a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 712 0x2141f8 0xa9793fae ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 713 0x2141fc 0xf85c03a1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 714 0x214200 0xca0a0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 715 0x214204 0xf9464fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 716 0x214208 0xca0b000b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 717 0x21420c 0xf90647e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 718 0x214210 0xa97a47b0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 719 0x214214 0xca0c0148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 720 0x214218 0xf94657ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 721 0x21421c 0xf94653e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 722 0x214220 0xf9064fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 723 0x214224 0x52190129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 724 0x214228 0xf9465bec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 725 0x21422c 0xca0e0148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 726 0x214230 0xf9465fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 727 0x214234 0x381f73a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 728 0x214238 0xa97b4ba9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 729 0x21423c 0xf9064beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 730 0x214240 0xca0d000b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 731 0x214244 0xf90657e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 732 0x214248 0xca100148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 733 0x21424c 0xf90653eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 734 0x214250 0xca0f018b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 735 0x214254 0xf94663ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 736 0x214258 0xf9466bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 737 0x21425c 0xf9065fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 738 0x214260 0xf94667ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 739 0x214264 0xa97ca3ae ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 740 0x214268 0xf9065beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 741 0x21426c 0xf94673eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 742 0x214270 0xca11018c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 743 0x214274 0xca12014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 744 0x214278 0xca0901a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 745 0x21427c 0xf9466fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 746 0x214280 0xf90663ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 747 0x214284 0xf94677ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 748 0x214288 0xca0e016b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 749 0x21428c 0xf9066bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 750 0x214290 0xa97dabae ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 751 0x214294 0xf90667e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 752 0x214298 0xf9467be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 753 0x21429c 0xca0101ad ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 754 0x2142a0 0xca080188 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 755 0x2142a4 0xf9066fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 756 0x2142a8 0xf9467fec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 757 0x2142ac 0x913223e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 758 0x2142b0 0xca0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 759 0x2142b4 0xf90677e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 760 0x2142b8 0xa97ea3ad ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 761 0x2142bc 0xf90673eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 762 0x2142c0 0xf94683eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 763 0x2142c4 0xf9067be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 764 0x2142c8 0xf94687e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 765 0x2142cc 0xca0a018a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 766 0x2142d0 0xca0d016b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 767 0x2142d4 0xca080128 :=
  ⟨wots_w704, wots_w705, wots_w706, wots_w707, wots_w708, wots_w709, wots_w710, wots_w711,
    wots_w712, wots_w713, wots_w714, wots_w715, wots_w716, wots_w717, wots_w718, wots_w719,
    wots_w720, wots_w721, wots_w722, wots_w723, wots_w724, wots_w725, wots_w726, wots_w727,
    wots_w728, wots_w729, wots_w730, wots_w731, wots_w732, wots_w733, wots_w734, wots_w735,
    wots_w736, wots_w737, wots_w738, wots_w739, wots_w740, wots_w741, wots_w742, wots_w743,
    wots_w744, wots_w745, wots_w746, wots_w747, wots_w748, wots_w749, wots_w750, wots_w751,
    wots_w752, wots_w753, wots_w754, wots_w755, wots_w756, wots_w757, wots_w758, wots_w759,
    wots_w760, wots_w761, wots_w762, wots_w763, wots_w764, wots_w765, wots_w766, wots_w767⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words11
