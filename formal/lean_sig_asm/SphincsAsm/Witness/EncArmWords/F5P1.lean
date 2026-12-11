module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F5Bytes

/-!
# Words 64 to 100 of `Common.Finalize.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem finalize_w64 : WordOk finalizeBytes Common.Finalize.code 64 0x213644 0xa94627ec := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w65 : WordOk finalizeBytes Common.Finalize.code 65 0x213648 0xca0e016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w66 : WordOk finalizeBytes Common.Finalize.code 66 0x21364c 0xa97e2bae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w67 : WordOk finalizeBytes Common.Finalize.code 67 0x213650 0xca0101ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w68 : WordOk finalizeBytes Common.Finalize.code 68 0x213654 0xca080188 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w69 : WordOk finalizeBytes Common.Finalize.code 69 0x213658 0xa9052fed := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w70 : WordOk finalizeBytes Common.Finalize.code 70 0x21365c 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w71 : WordOk finalizeBytes Common.Finalize.code 71 0x213660 0xa9472fec := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w72 : WordOk finalizeBytes Common.Finalize.code 72 0x213664 0xa90627e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w73 : WordOk finalizeBytes Common.Finalize.code 73 0x213668 0xa97f23ad := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w74 : WordOk finalizeBytes Common.Finalize.code 74 0x21366c 0xf94043e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem finalize_w75 : WordOk finalizeBytes Common.Finalize.code 75 0x213670 0xca0a018a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w76 : WordOk finalizeBytes Common.Finalize.code 76 0x213674 0xca0d016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w77 : WordOk finalizeBytes Common.Finalize.code 77 0x213678 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w78 : WordOk finalizeBytes Common.Finalize.code 78 0x21367c 0xa9072fea := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w79 : WordOk finalizeBytes Common.Finalize.code 79 0x213680 0xf90043e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem finalize_w80 : WordOk finalizeBytes Common.Finalize.code 80 0x213684 0x97fffe37 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem finalize_w81 : WordOk finalizeBytes Common.Finalize.code 81 0x213688 0xa94027e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w82 : WordOk finalizeBytes Common.Finalize.code 82 0x21368c 0xa9002668 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w83 : WordOk finalizeBytes Common.Finalize.code 83 0x213690 0xa9412be8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w84 : WordOk finalizeBytes Common.Finalize.code 84 0x213694 0xa9012a68 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w85 : WordOk finalizeBytes Common.Finalize.code 85 0x213698 0xa9574ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w86 : WordOk finalizeBytes Common.Finalize.code 86 0x21369c 0xa95657fc := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w87 : WordOk finalizeBytes Common.Finalize.code 87 0x2136a0 0xa9557bfd := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w88 : WordOk finalizeBytes Common.Finalize.code 88 0x2136a4 0x910603ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w89 : WordOk finalizeBytes Common.Finalize.code 89 0x2136a8 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

set_option maxRecDepth 100000 in
theorem finalize_w90 : WordOk finalizeBytes Common.Finalize.code 90 0x2136ac 0xb0000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem finalize_w91 : WordOk finalizeBytes Common.Finalize.code 91 0x2136b0 0x9118a042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w92 : WordOk finalizeBytes Common.Finalize.code 92 0x2136b4 0xaa1f03e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w93 : WordOk finalizeBytes Common.Finalize.code 93 0x2136b8 0xaa1403e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w94 : WordOk finalizeBytes Common.Finalize.code 94 0x2136bc 0x97fffe14 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem finalize_w95 : WordOk finalizeBytes Common.Finalize.code 95 0x2136c0 0xb0ffff60 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem finalize_w96 : WordOk finalizeBytes Common.Finalize.code 96 0x2136c4 0x910c2000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w97 : WordOk finalizeBytes Common.Finalize.code 97 0x2136c8 0xb0000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem finalize_w98 : WordOk finalizeBytes Common.Finalize.code 98 0x2136cc 0x9117e042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w99 : WordOk finalizeBytes Common.Finalize.code 99 0x2136d0 0x52800c61 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem finalize_w100 : WordOk finalizeBytes Common.Finalize.code 100 0x2136d4 0x97fffe0b := by
  word_ok (apply Encodes.bl)

/-- Words 64 to 100. -/
theorem finalize_words1 :
    WordOk finalizeBytes Common.Finalize.code 64 0x213644 0xa94627ec ∧
    WordOk finalizeBytes Common.Finalize.code 65 0x213648 0xca0e016b ∧
    WordOk finalizeBytes Common.Finalize.code 66 0x21364c 0xa97e2bae ∧
    WordOk finalizeBytes Common.Finalize.code 67 0x213650 0xca0101ad ∧
    WordOk finalizeBytes Common.Finalize.code 68 0x213654 0xca080188 ∧
    WordOk finalizeBytes Common.Finalize.code 69 0x213658 0xa9052fed ∧
    WordOk finalizeBytes Common.Finalize.code 70 0x21365c 0xca0e0129 ∧
    WordOk finalizeBytes Common.Finalize.code 71 0x213660 0xa9472fec ∧
    WordOk finalizeBytes Common.Finalize.code 72 0x213664 0xa90627e8 ∧
    WordOk finalizeBytes Common.Finalize.code 73 0x213668 0xa97f23ad ∧
    WordOk finalizeBytes Common.Finalize.code 74 0x21366c 0xf94043e9 ∧
    WordOk finalizeBytes Common.Finalize.code 75 0x213670 0xca0a018a ∧
    WordOk finalizeBytes Common.Finalize.code 76 0x213674 0xca0d016b ∧
    WordOk finalizeBytes Common.Finalize.code 77 0x213678 0xca080128 ∧
    WordOk finalizeBytes Common.Finalize.code 78 0x21367c 0xa9072fea ∧
    WordOk finalizeBytes Common.Finalize.code 79 0x213680 0xf90043e8 ∧
    WordOk finalizeBytes Common.Finalize.code 80 0x213684 0x97fffe37 ∧
    WordOk finalizeBytes Common.Finalize.code 81 0x213688 0xa94027e8 ∧
    WordOk finalizeBytes Common.Finalize.code 82 0x21368c 0xa9002668 ∧
    WordOk finalizeBytes Common.Finalize.code 83 0x213690 0xa9412be8 ∧
    WordOk finalizeBytes Common.Finalize.code 84 0x213694 0xa9012a68 ∧
    WordOk finalizeBytes Common.Finalize.code 85 0x213698 0xa9574ff4 ∧
    WordOk finalizeBytes Common.Finalize.code 86 0x21369c 0xa95657fc ∧
    WordOk finalizeBytes Common.Finalize.code 87 0x2136a0 0xa9557bfd ∧
    WordOk finalizeBytes Common.Finalize.code 88 0x2136a4 0x910603ff ∧
    WordOk finalizeBytes Common.Finalize.code 89 0x2136a8 0xd65f03c0 ∧
    WordOk finalizeBytes Common.Finalize.code 90 0x2136ac 0xb0000082 ∧
    WordOk finalizeBytes Common.Finalize.code 91 0x2136b0 0x9118a042 ∧
    WordOk finalizeBytes Common.Finalize.code 92 0x2136b4 0xaa1f03e0 ∧
    WordOk finalizeBytes Common.Finalize.code 93 0x2136b8 0xaa1403e1 ∧
    WordOk finalizeBytes Common.Finalize.code 94 0x2136bc 0x97fffe14 ∧
    WordOk finalizeBytes Common.Finalize.code 95 0x2136c0 0xb0ffff60 ∧
    WordOk finalizeBytes Common.Finalize.code 96 0x2136c4 0x910c2000 ∧
    WordOk finalizeBytes Common.Finalize.code 97 0x2136c8 0xb0000082 ∧
    WordOk finalizeBytes Common.Finalize.code 98 0x2136cc 0x9117e042 ∧
    WordOk finalizeBytes Common.Finalize.code 99 0x2136d0 0x52800c61 ∧
    WordOk finalizeBytes Common.Finalize.code 100 0x2136d4 0x97fffe0b :=
  ⟨finalize_w64, finalize_w65, finalize_w66, finalize_w67, finalize_w68, finalize_w69, finalize_w70,
    finalize_w71, finalize_w72, finalize_w73, finalize_w74, finalize_w75, finalize_w76,
    finalize_w77, finalize_w78, finalize_w79, finalize_w80, finalize_w81, finalize_w82,
    finalize_w83, finalize_w84, finalize_w85, finalize_w86, finalize_w87, finalize_w88,
    finalize_w89, finalize_w90, finalize_w91, finalize_w92, finalize_w93, finalize_w94,
    finalize_w95, finalize_w96, finalize_w97, finalize_w98, finalize_w99, finalize_w100⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.finalize_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.finalize_words1
