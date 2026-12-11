module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 576 to 639 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w576 : WordOk wotsBytes Sphincs.WotsLeaf.code 576 0x213fd8 0xf9419feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w577 : WordOk wotsBytes Sphincs.WotsLeaf.code 577 0x213fdc 0xf9012fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w578 : WordOk wotsBytes Sphincs.WotsLeaf.code 578 0x213fe0 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w579 : WordOk wotsBytes Sphincs.WotsLeaf.code 579 0x213fe4 0xf9413be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w580 : WordOk wotsBytes Sphincs.WotsLeaf.code 580 0x213fe8 0xf90133ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w581 : WordOk wotsBytes Sphincs.WotsLeaf.code 581 0x213fec 0xf90137e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w582 : WordOk wotsBytes Sphincs.WotsLeaf.code 582 0x213ff0 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w583 : WordOk wotsBytes Sphincs.WotsLeaf.code 583 0x213ff4 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w584 : WordOk wotsBytes Sphincs.WotsLeaf.code 584 0x213ff8 0xf9013fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w585 : WordOk wotsBytes Sphincs.WotsLeaf.code 585 0x213ffc 0xf9013be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w586 : WordOk wotsBytes Sphincs.WotsLeaf.code 586 0x214000 0x97fffbd8 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w587 : WordOk wotsBytes Sphincs.WotsLeaf.code 587 0x214004 0xaa1f03f9 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w588 : WordOk wotsBytes Sphincs.WotsLeaf.code 588 0x214008 0xf901a7ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w589 : WordOk wotsBytes Sphincs.WotsLeaf.code 589 0x21400c 0x17ffffa6 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w590 : WordOk wotsBytes Sphincs.WotsLeaf.code 590 0x214010 0x913143f7 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w591 : WordOk wotsBytes Sphincs.WotsLeaf.code 591 0x214014 0x52800255 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w592 : WordOk wotsBytes Sphincs.WotsLeaf.code 592 0x214018 0x14000004 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w593 : WordOk wotsBytes Sphincs.WotsLeaf.code 593 0x21401c 0xcb1802b5 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w594 : WordOk wotsBytes Sphincs.WotsLeaf.code 594 0x214020 0x8b1802f7 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w595 : WordOk wotsBytes Sphincs.WotsLeaf.code 595 0x214024 0xb4000b35 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem wots_w596 : WordOk wotsBytes Sphincs.WotsLeaf.code 596 0x214028 0xcb190368 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w597 : WordOk wotsBytes Sphincs.WotsLeaf.code 597 0x21402c 0xeb0802bf := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w598 : WordOk wotsBytes Sphincs.WotsLeaf.code 598 0x214030 0x9a8832b8 := by
  word_ok (apply Encodes.csel .CC)

set_option maxRecDepth 100000 in
theorem wots_w599 : WordOk wotsBytes Sphincs.WotsLeaf.code 599 0x214034 0x8b190301 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w600 : WordOk wotsBytes Sphincs.WotsLeaf.code 600 0x214038 0xeb19003f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w601 : WordOk wotsBytes Sphincs.WotsLeaf.code 601 0x21403c 0x54001803 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem wots_w602 : WordOk wotsBytes Sphincs.WotsLeaf.code 602 0x214040 0xf102243f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w603 : WordOk wotsBytes Sphincs.WotsLeaf.code 603 0x214044 0x540017c2 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem wots_w604 : WordOk wotsBytes Sphincs.WotsLeaf.code 604 0x214048 0x8b1902c0 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w605 : WordOk wotsBytes Sphincs.WotsLeaf.code 605 0x21404c 0xaa1703e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w606 : WordOk wotsBytes Sphincs.WotsLeaf.code 606 0x214050 0xaa1803e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w607 : WordOk wotsBytes Sphincs.WotsLeaf.code 607 0x214054 0x97fff196 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w608 : WordOk wotsBytes Sphincs.WotsLeaf.code 608 0x214058 0xf941a7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w609 : WordOk wotsBytes Sphincs.WotsLeaf.code 609 0x21405c 0x8b180119 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w610 : WordOk wotsBytes Sphincs.WotsLeaf.code 610 0x214060 0xf102233f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w611 : WordOk wotsBytes Sphincs.WotsLeaf.code 611 0x214064 0xf901a7f9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w612 : WordOk wotsBytes Sphincs.WotsLeaf.code 612 0x214068 0x54fffda1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w613 : WordOk wotsBytes Sphincs.WotsLeaf.code 613 0x21406c 0xa95fbfee := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w614 : WordOk wotsBytes Sphincs.WotsLeaf.code 614 0x214070 0xf94163e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w615 : WordOk wotsBytes Sphincs.WotsLeaf.code 615 0x214074 0xf94167ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w616 : WordOk wotsBytes Sphincs.WotsLeaf.code 616 0x214078 0xf9416be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w617 : WordOk wotsBytes Sphincs.WotsLeaf.code 617 0x21407c 0xf9416ff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w618 : WordOk wotsBytes Sphincs.WotsLeaf.code 618 0x214080 0xf94173ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w619 : WordOk wotsBytes Sphincs.WotsLeaf.code 619 0x214084 0xf94177ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w620 : WordOk wotsBytes Sphincs.WotsLeaf.code 620 0x214088 0xf9417beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w621 : WordOk wotsBytes Sphincs.WotsLeaf.code 621 0x21408c 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w622 : WordOk wotsBytes Sphincs.WotsLeaf.code 622 0x214090 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w623 : WordOk wotsBytes Sphincs.WotsLeaf.code 623 0x214094 0xf9410bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w624 : WordOk wotsBytes Sphincs.WotsLeaf.code 624 0x214098 0xa91fabe9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w625 : WordOk wotsBytes Sphincs.WotsLeaf.code 625 0x21409c 0xf94107e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w626 : WordOk wotsBytes Sphincs.WotsLeaf.code 626 0x2140a0 0xf9410fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w627 : WordOk wotsBytes Sphincs.WotsLeaf.code 627 0x2140a4 0xf9417fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w628 : WordOk wotsBytes Sphincs.WotsLeaf.code 628 0x2140a8 0xf94183f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w629 : WordOk wotsBytes Sphincs.WotsLeaf.code 629 0x2140ac 0xf94123e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w630 : WordOk wotsBytes Sphincs.WotsLeaf.code 630 0x2140b0 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w631 : WordOk wotsBytes Sphincs.WotsLeaf.code 631 0x2140b4 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w632 : WordOk wotsBytes Sphincs.WotsLeaf.code 632 0x2140b8 0xf94187ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w633 : WordOk wotsBytes Sphincs.WotsLeaf.code 633 0x2140bc 0xf90107e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w634 : WordOk wotsBytes Sphincs.WotsLeaf.code 634 0x2140c0 0xf94113e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w635 : WordOk wotsBytes Sphincs.WotsLeaf.code 635 0x2140c4 0xf9418bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w636 : WordOk wotsBytes Sphincs.WotsLeaf.code 636 0x2140c8 0xf9010be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w637 : WordOk wotsBytes Sphincs.WotsLeaf.code 637 0x2140cc 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w638 : WordOk wotsBytes Sphincs.WotsLeaf.code 638 0x2140d0 0xf94117ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w639 : WordOk wotsBytes Sphincs.WotsLeaf.code 639 0x2140d4 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

/-- Words 576 to 639. -/
theorem wots_words9 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 576 0x213fd8 0xf9419feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 577 0x213fdc 0xf9012fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 578 0x213fe0 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 579 0x213fe4 0xf9413be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 580 0x213fe8 0xf90133ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 581 0x213fec 0xf90137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 582 0x213ff0 0xca0c0228 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 583 0x213ff4 0xca0b0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 584 0x213ff8 0xf9013fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 585 0x213ffc 0xf9013be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 586 0x214000 0x97fffbd8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 587 0x214004 0xaa1f03f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 588 0x214008 0xf901a7ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 589 0x21400c 0x17ffffa6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 590 0x214010 0x913143f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 591 0x214014 0x52800255 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 592 0x214018 0x14000004 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 593 0x21401c 0xcb1802b5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 594 0x214020 0x8b1802f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 595 0x214024 0xb4000b35 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 596 0x214028 0xcb190368 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 597 0x21402c 0xeb0802bf ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 598 0x214030 0x9a8832b8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 599 0x214034 0x8b190301 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 600 0x214038 0xeb19003f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 601 0x21403c 0x54001803 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 602 0x214040 0xf102243f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 603 0x214044 0x540017c2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 604 0x214048 0x8b1902c0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 605 0x21404c 0xaa1703e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 606 0x214050 0xaa1803e2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 607 0x214054 0x97fff196 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 608 0x214058 0xf941a7e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 609 0x21405c 0x8b180119 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 610 0x214060 0xf102233f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 611 0x214064 0xf901a7f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 612 0x214068 0x54fffda1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 613 0x21406c 0xa95fbfee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 614 0x214070 0xf94163e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 615 0x214074 0xf94167ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 616 0x214078 0xf9416be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 617 0x21407c 0xf9416ff0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 618 0x214080 0xf94173ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 619 0x214084 0xf94177ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 620 0x214088 0xf9417beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 621 0x21408c 0xca0901c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 622 0x214090 0xca0a01ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 623 0x214094 0xf9410bee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 624 0x214098 0xa91fabe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 625 0x21409c 0xf94107e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 626 0x2140a0 0xf9410fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 627 0x2140a4 0xf9417fef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 628 0x2140a8 0xf94183f2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 629 0x2140ac 0xf94123e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 630 0x2140b0 0xca080128 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 631 0x2140b4 0xca1001c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 632 0x2140b8 0xf94187ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 633 0x2140bc 0xf90107e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 634 0x2140c0 0xf94113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 635 0x2140c4 0xf9418bf0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 636 0x2140c8 0xf9010be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 637 0x2140cc 0xca0c0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 638 0x2140d0 0xf94117ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 639 0x2140d4 0xca0d0108 :=
  ⟨wots_w576, wots_w577, wots_w578, wots_w579, wots_w580, wots_w581, wots_w582, wots_w583,
    wots_w584, wots_w585, wots_w586, wots_w587, wots_w588, wots_w589, wots_w590, wots_w591,
    wots_w592, wots_w593, wots_w594, wots_w595, wots_w596, wots_w597, wots_w598, wots_w599,
    wots_w600, wots_w601, wots_w602, wots_w603, wots_w604, wots_w605, wots_w606, wots_w607,
    wots_w608, wots_w609, wots_w610, wots_w611, wots_w612, wots_w613, wots_w614, wots_w615,
    wots_w616, wots_w617, wots_w618, wots_w619, wots_w620, wots_w621, wots_w622, wots_w623,
    wots_w624, wots_w625, wots_w626, wots_w627, wots_w628, wots_w629, wots_w630, wots_w631,
    wots_w632, wots_w633, wots_w634, wots_w635, wots_w636, wots_w637, wots_w638, wots_w639⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words9
