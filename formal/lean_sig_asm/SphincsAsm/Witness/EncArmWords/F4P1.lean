module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F4Bytes

/-!
# Words 64 to 89 of `Common.Update.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem update_w64 : WordOk updateBytes Common.Update.code 64 0x2134dc 0xa953268e := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w65 : WordOk updateBytes Common.Update.code 65 0x2134e0 0xa9052a8d := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w66 : WordOk updateBytes Common.Update.code 66 0x2134e4 0xca080168 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w67 : WordOk updateBytes Common.Update.code 67 0x2134e8 0xa9472a8b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w68 : WordOk updateBytes Common.Update.code 68 0x2134ec 0xca0e018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w69 : WordOk updateBytes Common.Update.code 69 0x2134f0 0xa9063288 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w70 : WordOk updateBytes Common.Update.code 70 0x2134f4 0xa954228d := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w71 : WordOk updateBytes Common.Update.code 71 0x2134f8 0xca090169 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w72 : WordOk updateBytes Common.Update.code 72 0x2134fc 0xf940428b := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem update_w73 : WordOk updateBytes Common.Update.code 73 0x213500 0xca0d014a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w74 : WordOk updateBytes Common.Update.code 74 0x213504 0xca080168 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w75 : WordOk updateBytes Common.Update.code 75 0x213508 0xa9072a89 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w76 : WordOk updateBytes Common.Update.code 76 0x21350c 0xf9004288 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem update_w77 : WordOk updateBytes Common.Update.code 77 0x213510 0x97fffe94 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem update_w78 : WordOk updateBytes Common.Update.code 78 0x213514 0xaa1f03e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w79 : WordOk updateBytes Common.Update.code 79 0x213518 0xf900aa9f := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem update_w80 : WordOk updateBytes Common.Update.code 80 0x21351c 0x17ffffbc := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem update_w81 : WordOk updateBytes Common.Update.code 81 0x213520 0xaa1403e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w82 : WordOk updateBytes Common.Update.code 82 0x213524 0xa9434ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w83 : WordOk updateBytes Common.Update.code 83 0x213528 0xa94257f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w84 : WordOk updateBytes Common.Update.code 84 0x21352c 0xa9415ff8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w85 : WordOk updateBytes Common.Update.code 85 0x213530 0xa8c47bfd := by
  word_ok (apply Encodes.ldp64 (some .Post))

set_option maxRecDepth 100000 in
theorem update_w86 : WordOk updateBytes Common.Update.code 86 0x213534 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

set_option maxRecDepth 100000 in
theorem update_w87 : WordOk updateBytes Common.Update.code 87 0x213538 0xb0000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem update_w88 : WordOk updateBytes Common.Update.code 88 0x21353c 0x91184042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem update_w89 : WordOk updateBytes Common.Update.code 89 0x213540 0x97fffe73 := by
  word_ok (apply Encodes.bl)

/-- Words 64 to 89. -/
theorem update_words1 :
    WordOk updateBytes Common.Update.code 64 0x2134dc 0xa953268e ∧
    WordOk updateBytes Common.Update.code 65 0x2134e0 0xa9052a8d ∧
    WordOk updateBytes Common.Update.code 66 0x2134e4 0xca080168 ∧
    WordOk updateBytes Common.Update.code 67 0x2134e8 0xa9472a8b ∧
    WordOk updateBytes Common.Update.code 68 0x2134ec 0xca0e018c ∧
    WordOk updateBytes Common.Update.code 69 0x2134f0 0xa9063288 ∧
    WordOk updateBytes Common.Update.code 70 0x2134f4 0xa954228d ∧
    WordOk updateBytes Common.Update.code 71 0x2134f8 0xca090169 ∧
    WordOk updateBytes Common.Update.code 72 0x2134fc 0xf940428b ∧
    WordOk updateBytes Common.Update.code 73 0x213500 0xca0d014a ∧
    WordOk updateBytes Common.Update.code 74 0x213504 0xca080168 ∧
    WordOk updateBytes Common.Update.code 75 0x213508 0xa9072a89 ∧
    WordOk updateBytes Common.Update.code 76 0x21350c 0xf9004288 ∧
    WordOk updateBytes Common.Update.code 77 0x213510 0x97fffe94 ∧
    WordOk updateBytes Common.Update.code 78 0x213514 0xaa1f03e0 ∧
    WordOk updateBytes Common.Update.code 79 0x213518 0xf900aa9f ∧
    WordOk updateBytes Common.Update.code 80 0x21351c 0x17ffffbc ∧
    WordOk updateBytes Common.Update.code 81 0x213520 0xaa1403e0 ∧
    WordOk updateBytes Common.Update.code 82 0x213524 0xa9434ff4 ∧
    WordOk updateBytes Common.Update.code 83 0x213528 0xa94257f6 ∧
    WordOk updateBytes Common.Update.code 84 0x21352c 0xa9415ff8 ∧
    WordOk updateBytes Common.Update.code 85 0x213530 0xa8c47bfd ∧
    WordOk updateBytes Common.Update.code 86 0x213534 0xd65f03c0 ∧
    WordOk updateBytes Common.Update.code 87 0x213538 0xb0000082 ∧
    WordOk updateBytes Common.Update.code 88 0x21353c 0x91184042 ∧
    WordOk updateBytes Common.Update.code 89 0x213540 0x97fffe73 :=
  ⟨update_w64, update_w65, update_w66, update_w67, update_w68, update_w69, update_w70, update_w71,
    update_w72, update_w73, update_w74, update_w75, update_w76, update_w77, update_w78, update_w79,
    update_w80, update_w81, update_w82, update_w83, update_w84, update_w85, update_w86, update_w87,
    update_w88, update_w89⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.update_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.update_words1
