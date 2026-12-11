module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 640 to 703 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w640 : WordOk wotsBytes Sphincs.WotsLeaf.code 640 0x2140d8 0xf9411bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w641 : WordOk wotsBytes Sphincs.WotsLeaf.code 641 0x2140dc 0xf9411fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w642 : WordOk wotsBytes Sphincs.WotsLeaf.code 642 0x2140e0 0xf90113e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w643 : WordOk wotsBytes Sphincs.WotsLeaf.code 643 0x2140e4 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w644 : WordOk wotsBytes Sphincs.WotsLeaf.code 644 0x2140e8 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w645 : WordOk wotsBytes Sphincs.WotsLeaf.code 645 0x2140ec 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w646 : WordOk wotsBytes Sphincs.WotsLeaf.code 646 0x2140f0 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w647 : WordOk wotsBytes Sphincs.WotsLeaf.code 647 0x2140f4 0xf9010fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w648 : WordOk wotsBytes Sphincs.WotsLeaf.code 648 0x2140f8 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w649 : WordOk wotsBytes Sphincs.WotsLeaf.code 649 0x2140fc 0xf9418fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w650 : WordOk wotsBytes Sphincs.WotsLeaf.code 650 0x214100 0xf90117e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w651 : WordOk wotsBytes Sphincs.WotsLeaf.code 651 0x214104 0xf9412be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w652 : WordOk wotsBytes Sphincs.WotsLeaf.code 652 0x214108 0xf94127ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w653 : WordOk wotsBytes Sphincs.WotsLeaf.code 653 0x21410c 0xf94193ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w654 : WordOk wotsBytes Sphincs.WotsLeaf.code 654 0x214110 0xf9011be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w655 : WordOk wotsBytes Sphincs.WotsLeaf.code 655 0x214114 0xf9412fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w656 : WordOk wotsBytes Sphincs.WotsLeaf.code 656 0x214118 0xf9413ff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w657 : WordOk wotsBytes Sphincs.WotsLeaf.code 657 0x21411c 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w658 : WordOk wotsBytes Sphincs.WotsLeaf.code 658 0x214120 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w659 : WordOk wotsBytes Sphincs.WotsLeaf.code 659 0x214124 0xf9011fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w660 : WordOk wotsBytes Sphincs.WotsLeaf.code 660 0x214128 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w661 : WordOk wotsBytes Sphincs.WotsLeaf.code 661 0x21412c 0xf94197ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w662 : WordOk wotsBytes Sphincs.WotsLeaf.code 662 0x214130 0xf90123eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w663 : WordOk wotsBytes Sphincs.WotsLeaf.code 663 0x214134 0xf94133eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w664 : WordOk wotsBytes Sphincs.WotsLeaf.code 664 0x214138 0xf9419bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w665 : WordOk wotsBytes Sphincs.WotsLeaf.code 665 0x21413c 0xf9012be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w666 : WordOk wotsBytes Sphincs.WotsLeaf.code 666 0x214140 0xf94137e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w667 : WordOk wotsBytes Sphincs.WotsLeaf.code 667 0x214144 0xf90127ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w668 : WordOk wotsBytes Sphincs.WotsLeaf.code 668 0x214148 0xf941a3ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w669 : WordOk wotsBytes Sphincs.WotsLeaf.code 669 0x21414c 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w670 : WordOk wotsBytes Sphincs.WotsLeaf.code 670 0x214150 0xf9419feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w671 : WordOk wotsBytes Sphincs.WotsLeaf.code 671 0x214154 0xf9012fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w672 : WordOk wotsBytes Sphincs.WotsLeaf.code 672 0x214158 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w673 : WordOk wotsBytes Sphincs.WotsLeaf.code 673 0x21415c 0xf9413be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w674 : WordOk wotsBytes Sphincs.WotsLeaf.code 674 0x214160 0xf90133ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w675 : WordOk wotsBytes Sphincs.WotsLeaf.code 675 0x214164 0xf90137e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w676 : WordOk wotsBytes Sphincs.WotsLeaf.code 676 0x214168 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w677 : WordOk wotsBytes Sphincs.WotsLeaf.code 677 0x21416c 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w678 : WordOk wotsBytes Sphincs.WotsLeaf.code 678 0x214170 0xf9013fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w679 : WordOk wotsBytes Sphincs.WotsLeaf.code 679 0x214174 0xf9013be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w680 : WordOk wotsBytes Sphincs.WotsLeaf.code 680 0x214178 0x97fffb7a := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w681 : WordOk wotsBytes Sphincs.WotsLeaf.code 681 0x21417c 0xaa1f03f9 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w682 : WordOk wotsBytes Sphincs.WotsLeaf.code 682 0x214180 0xf901a7ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w683 : WordOk wotsBytes Sphincs.WotsLeaf.code 683 0x214184 0x17ffffa6 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w684 : WordOk wotsBytes Sphincs.WotsLeaf.code 684 0x214188 0x913223e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w685 : WordOk wotsBytes Sphincs.WotsLeaf.code 685 0x21418c 0x9107e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w686 : WordOk wotsBytes Sphincs.WotsLeaf.code 686 0x214190 0x52801902 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w687 : WordOk wotsBytes Sphincs.WotsLeaf.code 687 0x214194 0x97fff146 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w688 : WordOk wotsBytes Sphincs.WotsLeaf.code 688 0x214198 0xf102273f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w689 : WordOk wotsBytes Sphincs.WotsLeaf.code 689 0x21419c 0x540016c2 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem wots_w690 : WordOk wotsBytes Sphincs.WotsLeaf.code 690 0x2141a0 0xd10243a0 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w691 : WordOk wotsBytes Sphincs.WotsLeaf.code 691 0x2141a4 0xaa1603e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w692 : WordOk wotsBytes Sphincs.WotsLeaf.code 692 0x2141a8 0xaa1903e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w693 : WordOk wotsBytes Sphincs.WotsLeaf.code 693 0x2141ac 0xa93effbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w694 : WordOk wotsBytes Sphincs.WotsLeaf.code 694 0x2141b0 0xa93dffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w695 : WordOk wotsBytes Sphincs.WotsLeaf.code 695 0x2141b4 0xa93cffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w696 : WordOk wotsBytes Sphincs.WotsLeaf.code 696 0x2141b8 0xa93bffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w697 : WordOk wotsBytes Sphincs.WotsLeaf.code 697 0x2141bc 0xa93affbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w698 : WordOk wotsBytes Sphincs.WotsLeaf.code 698 0x2141c0 0xa939ffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w699 : WordOk wotsBytes Sphincs.WotsLeaf.code 699 0x2141c4 0xa938ffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w700 : WordOk wotsBytes Sphincs.WotsLeaf.code 700 0x2141c8 0xa937ffbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w701 : WordOk wotsBytes Sphincs.WotsLeaf.code 701 0x2141cc 0xf81703bf := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w702 : WordOk wotsBytes Sphincs.WotsLeaf.code 702 0x2141d0 0x97fff137 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w703 : WordOk wotsBytes Sphincs.WotsLeaf.code 703 0x2141d4 0xd10243a9 := by
  word_ok (apply Encodes.sub_imm .S0)

/-- Words 640 to 703. -/
theorem wots_words10 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 640 0x2140d8 0xf9411bec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 641 0x2140dc 0xf9411fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 642 0x2140e0 0xf90113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 643 0x2140e4 0xca0b0148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 644 0x2140e8 0xca0e000b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 645 0x2140ec 0xca1201aa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 646 0x2140f0 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 647 0x2140f4 0xf9010fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 648 0x2140f8 0xca0f0189 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 649 0x2140fc 0xf9418fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 650 0x214100 0xf90117e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 651 0x214104 0xf9412be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 652 0x214108 0xf94127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 653 0x21410c 0xf94193ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 654 0x214110 0xf9011be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 655 0x214114 0xf9412fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 656 0x214118 0xf9413ff1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 657 0x21411c 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 658 0x214120 0xca10018c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 659 0x214124 0xf9011fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 660 0x214128 0xca0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 661 0x21412c 0xf94197ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 662 0x214130 0xf90123eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 663 0x214134 0xf94133eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 664 0x214138 0xf9419bed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 665 0x21413c 0xf9012be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 666 0x214140 0xf94137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 667 0x214144 0xf90127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 668 0x214148 0xf941a3ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 669 0x21414c 0xca0a016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 670 0x214150 0xf9419feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 671 0x214154 0xf9012fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 672 0x214158 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 673 0x21415c 0xf9413be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 674 0x214160 0xf90133ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 675 0x214164 0xf90137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 676 0x214168 0xca0c0228 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 677 0x21416c 0xca0b0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 678 0x214170 0xf9013fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 679 0x214174 0xf9013be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 680 0x214178 0x97fffb7a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 681 0x21417c 0xaa1f03f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 682 0x214180 0xf901a7ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 683 0x214184 0x17ffffa6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 684 0x214188 0x913223e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 685 0x21418c 0x9107e3e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 686 0x214190 0x52801902 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 687 0x214194 0x97fff146 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 688 0x214198 0xf102273f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 689 0x21419c 0x540016c2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 690 0x2141a0 0xd10243a0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 691 0x2141a4 0xaa1603e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 692 0x2141a8 0xaa1903e2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 693 0x2141ac 0xa93effbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 694 0x2141b0 0xa93dffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 695 0x2141b4 0xa93cffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 696 0x2141b8 0xa93bffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 697 0x2141bc 0xa93affbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 698 0x2141c0 0xa939ffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 699 0x2141c4 0xa938ffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 700 0x2141c8 0xa937ffbf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 701 0x2141cc 0xf81703bf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 702 0x2141d0 0x97fff137 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 703 0x2141d4 0xd10243a9 :=
  ⟨wots_w640, wots_w641, wots_w642, wots_w643, wots_w644, wots_w645, wots_w646, wots_w647,
    wots_w648, wots_w649, wots_w650, wots_w651, wots_w652, wots_w653, wots_w654, wots_w655,
    wots_w656, wots_w657, wots_w658, wots_w659, wots_w660, wots_w661, wots_w662, wots_w663,
    wots_w664, wots_w665, wots_w666, wots_w667, wots_w668, wots_w669, wots_w670, wots_w671,
    wots_w672, wots_w673, wots_w674, wots_w675, wots_w676, wots_w677, wots_w678, wots_w679,
    wots_w680, wots_w681, wots_w682, wots_w683, wots_w684, wots_w685, wots_w686, wots_w687,
    wots_w688, wots_w689, wots_w690, wots_w691, wots_w692, wots_w693, wots_w694, wots_w695,
    wots_w696, wots_w697, wots_w698, wots_w699, wots_w700, wots_w701, wots_w702, wots_w703⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words10
