module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 704 to 767 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w704 : WordOk verifyBytes Sphincs.SphincsVerify.code 704 0x211244 0x91032274 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w705 : WordOk verifyBytes Sphincs.SphincsVerify.code 705 0x211248 0x528018c9 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w706 : WordOk verifyBytes Sphincs.SphincsVerify.code 706 0x21124c 0xa9015be8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w707 : WordOk verifyBytes Sphincs.SphincsVerify.code 707 0x211250 0x910173ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w708 : WordOk verifyBytes Sphincs.SphincsVerify.code 708 0x211254 0x5280006b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w709 : WordOk verifyBytes Sphincs.SphincsVerify.code 709 0x211258 0xdac00d08 := by
  word_ok (apply Encodes.rev_x)

set_option maxRecDepth 100000 in
theorem verify_w710 : WordOk verifyBytes Sphincs.SphincsVerify.code 710 0x21125c 0x52801119 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w711 : WordOk verifyBytes Sphincs.SphincsVerify.code 711 0x211260 0xf90013f8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w712 : WordOk verifyBytes Sphincs.SphincsVerify.code 712 0x211264 0xf9001be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w713 : WordOk verifyBytes Sphincs.SphincsVerify.code 713 0x211268 0xf87c7b13 := by
  word_ok (apply Encodes.ldr64_reg .UXTX .E3)

set_option maxRecDepth 100000 in
theorem verify_w714 : WordOk verifyBytes Sphincs.SphincsVerify.code 714 0x21126c 0xf80012a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w715 : WordOk verifyBytes Sphincs.SphincsVerify.code 715 0x211270 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w716 : WordOk verifyBytes Sphincs.SphincsVerify.code 716 0x211274 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w717 : WordOk verifyBytes Sphincs.SphincsVerify.code 717 0x211278 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w718 : WordOk verifyBytes Sphincs.SphincsVerify.code 718 0x21127c 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w719 : WordOk verifyBytes Sphincs.SphincsVerify.code 719 0x211280 0x2a1c2a68 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w720 : WordOk verifyBytes Sphincs.SphincsVerify.code 720 0x211284 0x390002bf := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w721 : WordOk verifyBytes Sphincs.SphincsVerify.code 721 0x211288 0x9b092b96 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem verify_w722 : WordOk verifyBytes Sphincs.SphincsVerify.code 722 0x21128c 0x390026ab := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem verify_w723 : WordOk verifyBytes Sphincs.SphincsVerify.code 723 0x211290 0x5ac00908 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem verify_w724 : WordOk verifyBytes Sphincs.SphincsVerify.code 724 0x211294 0xb800a2ba := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w725 : WordOk verifyBytes Sphincs.SphincsVerify.code 725 0x211298 0xb800e2bf := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w726 : WordOk verifyBytes Sphincs.SphincsVerify.code 726 0x21129c 0xb80122a8 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem verify_w727 : WordOk verifyBytes Sphincs.SphincsVerify.code 727 0x2112a0 0x97fffd16 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w728 : WordOk verifyBytes Sphincs.SphincsVerify.code 728 0x2112a4 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w729 : WordOk verifyBytes Sphincs.SphincsVerify.code 729 0x2112a8 0x9100e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w730 : WordOk verifyBytes Sphincs.SphincsVerify.code 730 0x2112ac 0x52800242 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w731 : WordOk verifyBytes Sphincs.SphincsVerify.code 731 0x2112b0 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w732 : WordOk verifyBytes Sphincs.SphincsVerify.code 732 0x2112b4 0x9400084a := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w733 : WordOk verifyBytes Sphincs.SphincsVerify.code 733 0x2112b8 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w734 : WordOk verifyBytes Sphincs.SphincsVerify.code 734 0x2112bc 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w735 : WordOk verifyBytes Sphincs.SphincsVerify.code 735 0x2112c0 0x528002c2 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w736 : WordOk verifyBytes Sphincs.SphincsVerify.code 736 0x2112c4 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w737 : WordOk verifyBytes Sphincs.SphincsVerify.code 737 0x2112c8 0x91204021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w738 : WordOk verifyBytes Sphincs.SphincsVerify.code 738 0x2112cc 0x94000844 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w739 : WordOk verifyBytes Sphincs.SphincsVerify.code 739 0x2112d0 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w740 : WordOk verifyBytes Sphincs.SphincsVerify.code 740 0x2112d4 0x9102d2c1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w741 : WordOk verifyBytes Sphincs.SphincsVerify.code 741 0x2112d8 0x52800242 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w742 : WordOk verifyBytes Sphincs.SphincsVerify.code 742 0x2112dc 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w743 : WordOk verifyBytes Sphincs.SphincsVerify.code 743 0x2112e0 0xf90017f6 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w744 : WordOk verifyBytes Sphincs.SphincsVerify.code 744 0x2112e4 0x9400083e := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w745 : WordOk verifyBytes Sphincs.SphincsVerify.code 745 0x2112e8 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w746 : WordOk verifyBytes Sphincs.SphincsVerify.code 746 0x2112ec 0x91400be1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w747 : WordOk verifyBytes Sphincs.SphincsVerify.code 747 0x2112f0 0x910f4000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w748 : WordOk verifyBytes Sphincs.SphincsVerify.code 748 0x2112f4 0x91246021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w749 : WordOk verifyBytes Sphincs.SphincsVerify.code 749 0x2112f8 0x94000893 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w750 : WordOk verifyBytes Sphincs.SphincsVerify.code 750 0x2112fc 0x91400fed := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w751 : WordOk verifyBytes Sphincs.SphincsVerify.code 751 0x211300 0xaa1f03f8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w752 : WordOk verifyBytes Sphincs.SphincsVerify.code 752 0x211304 0x913b01ad := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w753 : WordOk verifyBytes Sphincs.SphincsVerify.code 753 0x211308 0x52800248 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w754 : WordOk verifyBytes Sphincs.SphincsVerify.code 754 0x21130c 0xf94017e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w755 : WordOk verifyBytes Sphincs.SphincsVerify.code 755 0x211310 0x5280002b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w756 : WordOk verifyBytes Sphincs.SphincsVerify.code 756 0x211314 0x9b082708 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem verify_w757 : WordOk verifyBytes Sphincs.SphincsVerify.code 757 0x211318 0x794a41ac := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w758 : WordOk verifyBytes Sphincs.SphincsVerify.code 758 0x21131c 0x9ad8216b := by
  word_ok (apply Encodes.lslv)

set_option maxRecDepth 100000 in
theorem verify_w759 : WordOk verifyBytes Sphincs.SphincsVerify.code 759 0x211320 0xf961ebe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w760 : WordOk verifyBytes Sphincs.SphincsVerify.code 760 0x211324 0xf961efea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w761 : WordOk verifyBytes Sphincs.SphincsVerify.code 761 0x211328 0x91400be0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w762 : WordOk verifyBytes Sphincs.SphincsVerify.code 762 0x21132c 0x791e81ac := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w763 : WordOk verifyBytes Sphincs.SphincsVerify.code 763 0x211330 0x914013ec := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w764 : WordOk verifyBytes Sphincs.SphincsVerify.code 764 0x211334 0xea13017f := by
  word_ok (apply Encodes.ands_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w765 : WordOk verifyBytes Sphincs.SphincsVerify.code 765 0x211338 0x9137c18c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w766 : WordOk verifyBytes Sphincs.SphincsVerify.code 766 0x21133c 0xf926fbe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w767 : WordOk verifyBytes Sphincs.SphincsVerify.code 767 0x211340 0x91246000 := by
  word_ok (apply Encodes.add_imm .S0)

/-- Words 704 to 767. -/
theorem verify_words11 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 704 0x211244 0x91032274 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 705 0x211248 0x528018c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 706 0x21124c 0xa9015be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 707 0x211250 0x910173ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 708 0x211254 0x5280006b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 709 0x211258 0xdac00d08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 710 0x21125c 0x52801119 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 711 0x211260 0xf90013f8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 712 0x211264 0xf9001be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 713 0x211268 0xf87c7b13 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 714 0x21126c 0xf80012a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 715 0x211270 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 716 0x211274 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 717 0x211278 0x2a1f03e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 718 0x21127c 0x52802b02 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 719 0x211280 0x2a1c2a68 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 720 0x211284 0x390002bf ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 721 0x211288 0x9b092b96 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 722 0x21128c 0x390026ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 723 0x211290 0x5ac00908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 724 0x211294 0xb800a2ba ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 725 0x211298 0xb800e2bf ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 726 0x21129c 0xb80122a8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 727 0x2112a0 0x97fffd16 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 728 0x2112a4 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 729 0x2112a8 0x9100e3e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 730 0x2112ac 0x52800242 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 731 0x2112b0 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 732 0x2112b4 0x9400084a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 733 0x2112b8 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 734 0x2112bc 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 735 0x2112c0 0x528002c2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 736 0x2112c4 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 737 0x2112c8 0x91204021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 738 0x2112cc 0x94000844 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 739 0x2112d0 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 740 0x2112d4 0x9102d2c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 741 0x2112d8 0x52800242 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 742 0x2112dc 0x91246000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 743 0x2112e0 0xf90017f6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 744 0x2112e4 0x9400083e ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 745 0x2112e8 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 746 0x2112ec 0x91400be1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 747 0x2112f0 0x910f4000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 748 0x2112f4 0x91246021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 749 0x2112f8 0x94000893 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 750 0x2112fc 0x91400fed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 751 0x211300 0xaa1f03f8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 752 0x211304 0x913b01ad ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 753 0x211308 0x52800248 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 754 0x21130c 0xf94017e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 755 0x211310 0x5280002b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 756 0x211314 0x9b082708 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 757 0x211318 0x794a41ac ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 758 0x21131c 0x9ad8216b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 759 0x211320 0xf961ebe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 760 0x211324 0xf961efea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 761 0x211328 0x91400be0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 762 0x21132c 0x791e81ac ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 763 0x211330 0x914013ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 764 0x211334 0xea13017f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 765 0x211338 0x9137c18c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 766 0x21133c 0xf926fbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 767 0x211340 0x91246000 :=
  ⟨verify_w704, verify_w705, verify_w706, verify_w707, verify_w708, verify_w709, verify_w710,
    verify_w711, verify_w712, verify_w713, verify_w714, verify_w715, verify_w716, verify_w717,
    verify_w718, verify_w719, verify_w720, verify_w721, verify_w722, verify_w723, verify_w724,
    verify_w725, verify_w726, verify_w727, verify_w728, verify_w729, verify_w730, verify_w731,
    verify_w732, verify_w733, verify_w734, verify_w735, verify_w736, verify_w737, verify_w738,
    verify_w739, verify_w740, verify_w741, verify_w742, verify_w743, verify_w744, verify_w745,
    verify_w746, verify_w747, verify_w748, verify_w749, verify_w750, verify_w751, verify_w752,
    verify_w753, verify_w754, verify_w755, verify_w756, verify_w757, verify_w758, verify_w759,
    verify_w760, verify_w761, verify_w762, verify_w763, verify_w764, verify_w765, verify_w766,
    verify_w767⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words11
