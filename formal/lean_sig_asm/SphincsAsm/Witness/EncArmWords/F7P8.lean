module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 512 to 575 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w512 : WordOk wotsBytes Sphincs.WotsLeaf.code 512 0x213ed8 0xaa1803e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w513 : WordOk wotsBytes Sphincs.WotsLeaf.code 513 0x213edc 0x97fff1f4 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w514 : WordOk wotsBytes Sphincs.WotsLeaf.code 514 0x213ee0 0xf941a7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w515 : WordOk wotsBytes Sphincs.WotsLeaf.code 515 0x213ee4 0x8b180119 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w516 : WordOk wotsBytes Sphincs.WotsLeaf.code 516 0x213ee8 0xf102233f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w517 : WordOk wotsBytes Sphincs.WotsLeaf.code 517 0x213eec 0xf901a7f9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w518 : WordOk wotsBytes Sphincs.WotsLeaf.code 518 0x213ef0 0x54fffda1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w519 : WordOk wotsBytes Sphincs.WotsLeaf.code 519 0x213ef4 0xa95fbfee := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w520 : WordOk wotsBytes Sphincs.WotsLeaf.code 520 0x213ef8 0xf94163e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w521 : WordOk wotsBytes Sphincs.WotsLeaf.code 521 0x213efc 0xf94167ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w522 : WordOk wotsBytes Sphincs.WotsLeaf.code 522 0x213f00 0xf9416be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w523 : WordOk wotsBytes Sphincs.WotsLeaf.code 523 0x213f04 0xf9416ff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w524 : WordOk wotsBytes Sphincs.WotsLeaf.code 524 0x213f08 0xf94173ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w525 : WordOk wotsBytes Sphincs.WotsLeaf.code 525 0x213f0c 0xf94177ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w526 : WordOk wotsBytes Sphincs.WotsLeaf.code 526 0x213f10 0xf9417beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w527 : WordOk wotsBytes Sphincs.WotsLeaf.code 527 0x213f14 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w528 : WordOk wotsBytes Sphincs.WotsLeaf.code 528 0x213f18 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w529 : WordOk wotsBytes Sphincs.WotsLeaf.code 529 0x213f1c 0xf9410bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w530 : WordOk wotsBytes Sphincs.WotsLeaf.code 530 0x213f20 0xa91fabe9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w531 : WordOk wotsBytes Sphincs.WotsLeaf.code 531 0x213f24 0xf94107e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w532 : WordOk wotsBytes Sphincs.WotsLeaf.code 532 0x213f28 0xf9410fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w533 : WordOk wotsBytes Sphincs.WotsLeaf.code 533 0x213f2c 0xf9417fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w534 : WordOk wotsBytes Sphincs.WotsLeaf.code 534 0x213f30 0xf94183f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w535 : WordOk wotsBytes Sphincs.WotsLeaf.code 535 0x213f34 0xf94123e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w536 : WordOk wotsBytes Sphincs.WotsLeaf.code 536 0x213f38 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w537 : WordOk wotsBytes Sphincs.WotsLeaf.code 537 0x213f3c 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w538 : WordOk wotsBytes Sphincs.WotsLeaf.code 538 0x213f40 0xf94187ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w539 : WordOk wotsBytes Sphincs.WotsLeaf.code 539 0x213f44 0xf90107e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w540 : WordOk wotsBytes Sphincs.WotsLeaf.code 540 0x213f48 0xf94113e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w541 : WordOk wotsBytes Sphincs.WotsLeaf.code 541 0x213f4c 0xf9418bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w542 : WordOk wotsBytes Sphincs.WotsLeaf.code 542 0x213f50 0xf9010be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w543 : WordOk wotsBytes Sphincs.WotsLeaf.code 543 0x213f54 0xca0c0149 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w544 : WordOk wotsBytes Sphincs.WotsLeaf.code 544 0x213f58 0xf94117ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w545 : WordOk wotsBytes Sphincs.WotsLeaf.code 545 0x213f5c 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w546 : WordOk wotsBytes Sphincs.WotsLeaf.code 546 0x213f60 0xf9411bec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w547 : WordOk wotsBytes Sphincs.WotsLeaf.code 547 0x213f64 0xf9411fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w548 : WordOk wotsBytes Sphincs.WotsLeaf.code 548 0x213f68 0xf90113e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w549 : WordOk wotsBytes Sphincs.WotsLeaf.code 549 0x213f6c 0xca0b0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w550 : WordOk wotsBytes Sphincs.WotsLeaf.code 550 0x213f70 0xca0e000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w551 : WordOk wotsBytes Sphincs.WotsLeaf.code 551 0x213f74 0xca1201aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w552 : WordOk wotsBytes Sphincs.WotsLeaf.code 552 0x213f78 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w553 : WordOk wotsBytes Sphincs.WotsLeaf.code 553 0x213f7c 0xf9010fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w554 : WordOk wotsBytes Sphincs.WotsLeaf.code 554 0x213f80 0xca0f0189 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w555 : WordOk wotsBytes Sphincs.WotsLeaf.code 555 0x213f84 0xf9418fed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w556 : WordOk wotsBytes Sphincs.WotsLeaf.code 556 0x213f88 0xf90117e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w557 : WordOk wotsBytes Sphincs.WotsLeaf.code 557 0x213f8c 0xf9412be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w558 : WordOk wotsBytes Sphincs.WotsLeaf.code 558 0x213f90 0xf94127ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w559 : WordOk wotsBytes Sphincs.WotsLeaf.code 559 0x213f94 0xf94193ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w560 : WordOk wotsBytes Sphincs.WotsLeaf.code 560 0x213f98 0xf9011be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w561 : WordOk wotsBytes Sphincs.WotsLeaf.code 561 0x213f9c 0xf9412fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w562 : WordOk wotsBytes Sphincs.WotsLeaf.code 562 0x213fa0 0xf9413ff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w563 : WordOk wotsBytes Sphincs.WotsLeaf.code 563 0x213fa4 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w564 : WordOk wotsBytes Sphincs.WotsLeaf.code 564 0x213fa8 0xca10018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w565 : WordOk wotsBytes Sphincs.WotsLeaf.code 565 0x213fac 0xf9011fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w566 : WordOk wotsBytes Sphincs.WotsLeaf.code 566 0x213fb0 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w567 : WordOk wotsBytes Sphincs.WotsLeaf.code 567 0x213fb4 0xf94197ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w568 : WordOk wotsBytes Sphincs.WotsLeaf.code 568 0x213fb8 0xf90123eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w569 : WordOk wotsBytes Sphincs.WotsLeaf.code 569 0x213fbc 0xf94133eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w570 : WordOk wotsBytes Sphincs.WotsLeaf.code 570 0x213fc0 0xf9419bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w571 : WordOk wotsBytes Sphincs.WotsLeaf.code 571 0x213fc4 0xf9012be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w572 : WordOk wotsBytes Sphincs.WotsLeaf.code 572 0x213fc8 0xf94137e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w573 : WordOk wotsBytes Sphincs.WotsLeaf.code 573 0x213fcc 0xf90127ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w574 : WordOk wotsBytes Sphincs.WotsLeaf.code 574 0x213fd0 0xf941a3ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w575 : WordOk wotsBytes Sphincs.WotsLeaf.code 575 0x213fd4 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

/-- Words 512 to 575. -/
theorem wots_words8 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 512 0x213ed8 0xaa1803e2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 513 0x213edc 0x97fff1f4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 514 0x213ee0 0xf941a7e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 515 0x213ee4 0x8b180119 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 516 0x213ee8 0xf102233f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 517 0x213eec 0xf901a7f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 518 0x213ef0 0x54fffda1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 519 0x213ef4 0xa95fbfee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 520 0x213ef8 0xf94163e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 521 0x213efc 0xf94167ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 522 0x213f00 0xf9416be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 523 0x213f04 0xf9416ff0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 524 0x213f08 0xf94173ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 525 0x213f0c 0xf94177ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 526 0x213f10 0xf9417beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 527 0x213f14 0xca0901c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 528 0x213f18 0xca0a01ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 529 0x213f1c 0xf9410bee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 530 0x213f20 0xa91fabe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 531 0x213f24 0xf94107e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 532 0x213f28 0xf9410fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 533 0x213f2c 0xf9417fef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 534 0x213f30 0xf94183f2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 535 0x213f34 0xf94123e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 536 0x213f38 0xca080128 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 537 0x213f3c 0xca1001c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 538 0x213f40 0xf94187ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 539 0x213f44 0xf90107e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 540 0x213f48 0xf94113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 541 0x213f4c 0xf9418bf0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 542 0x213f50 0xf9010be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 543 0x213f54 0xca0c0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 544 0x213f58 0xf94117ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 545 0x213f5c 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 546 0x213f60 0xf9411bec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 547 0x213f64 0xf9411fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 548 0x213f68 0xf90113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 549 0x213f6c 0xca0b0148 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 550 0x213f70 0xca0e000b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 551 0x213f74 0xca1201aa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 552 0x213f78 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 553 0x213f7c 0xf9010fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 554 0x213f80 0xca0f0189 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 555 0x213f84 0xf9418fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 556 0x213f88 0xf90117e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 557 0x213f8c 0xf9412be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 558 0x213f90 0xf94127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 559 0x213f94 0xf94193ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 560 0x213f98 0xf9011be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 561 0x213f9c 0xf9412fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 562 0x213fa0 0xf9413ff1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 563 0x213fa4 0xca0d0108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 564 0x213fa8 0xca10018c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 565 0x213fac 0xf9011fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 566 0x213fb0 0xca0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 567 0x213fb4 0xf94197ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 568 0x213fb8 0xf90123eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 569 0x213fbc 0xf94133eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 570 0x213fc0 0xf9419bed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 571 0x213fc4 0xf9012be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 572 0x213fc8 0xf94137e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 573 0x213fcc 0xf90127ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 574 0x213fd0 0xf941a3ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 575 0x213fd4 0xca0a016a :=
  ⟨wots_w512, wots_w513, wots_w514, wots_w515, wots_w516, wots_w517, wots_w518, wots_w519,
    wots_w520, wots_w521, wots_w522, wots_w523, wots_w524, wots_w525, wots_w526, wots_w527,
    wots_w528, wots_w529, wots_w530, wots_w531, wots_w532, wots_w533, wots_w534, wots_w535,
    wots_w536, wots_w537, wots_w538, wots_w539, wots_w540, wots_w541, wots_w542, wots_w543,
    wots_w544, wots_w545, wots_w546, wots_w547, wots_w548, wots_w549, wots_w550, wots_w551,
    wots_w552, wots_w553, wots_w554, wots_w555, wots_w556, wots_w557, wots_w558, wots_w559,
    wots_w560, wots_w561, wots_w562, wots_w563, wots_w564, wots_w565, wots_w566, wots_w567,
    wots_w568, wots_w569, wots_w570, wots_w571, wots_w572, wots_w573, wots_w574, wots_w575⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words8
