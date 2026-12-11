module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F5Bytes

/-!
# Words 0 to 63 of `Common.Finalize.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem finalize_w0 : WordOk finalizeBytes Common.Finalize.code 0 0x213544 0xd10603ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w1 : WordOk finalizeBytes Common.Finalize.code 1 0x213548 0xa9157bfd := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w2 : WordOk finalizeBytes Common.Finalize.code 2 0x21354c 0xa91657fc := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w3 : WordOk finalizeBytes Common.Finalize.code 3 0x213550 0xa9174ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w4 : WordOk finalizeBytes Common.Finalize.code 4 0x213554 0x910543fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w5 : WordOk finalizeBytes Common.Finalize.code 5 0x213558 0xaa0003f3 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w6 : WordOk finalizeBytes Common.Finalize.code 6 0x21355c 0x910003e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w7 : WordOk finalizeBytes Common.Finalize.code 7 0x213560 0x52801902 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem finalize_w8 : WordOk finalizeBytes Common.Finalize.code 8 0x213564 0xaa0103f5 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w9 : WordOk finalizeBytes Common.Finalize.code 9 0x213568 0x97fff451 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem finalize_w10 : WordOk finalizeBytes Common.Finalize.code 10 0x21356c 0xf940aab4 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem finalize_w11 : WordOk finalizeBytes Common.Finalize.code 11 0x213570 0xf102269f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w12 : WordOk finalizeBytes Common.Finalize.code 12 0x213574 0x540009c2 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem finalize_w13 : WordOk finalizeBytes Common.Finalize.code 13 0x213578 0xf102229f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w14 : WordOk finalizeBytes Common.Finalize.code 14 0x21357c 0x54000a20 := by
  word_ok (apply Encodes.b_cond .EQ)

set_option maxRecDepth 100000 in
theorem finalize_w15 : WordOk finalizeBytes Common.Finalize.code 15 0x213580 0xd10223a0 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w16 : WordOk finalizeBytes Common.Finalize.code 16 0x213584 0x910322a1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w17 : WordOk finalizeBytes Common.Finalize.code 17 0x213588 0xaa1403e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w18 : WordOk finalizeBytes Common.Finalize.code 18 0x21358c 0xa93f7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w19 : WordOk finalizeBytes Common.Finalize.code 19 0x213590 0xd10223b5 := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w20 : WordOk finalizeBytes Common.Finalize.code 20 0x213594 0xa93e7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w21 : WordOk finalizeBytes Common.Finalize.code 21 0x213598 0xa93d7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w22 : WordOk finalizeBytes Common.Finalize.code 22 0x21359c 0xa93c7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w23 : WordOk finalizeBytes Common.Finalize.code 23 0x2135a0 0xa93b7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w24 : WordOk finalizeBytes Common.Finalize.code 24 0x2135a4 0xa93a7fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w25 : WordOk finalizeBytes Common.Finalize.code 25 0x2135a8 0xa9397fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w26 : WordOk finalizeBytes Common.Finalize.code 26 0x2135ac 0xa9387fbf := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w27 : WordOk finalizeBytes Common.Finalize.code 27 0x2135b0 0xf81783bf := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem finalize_w28 : WordOk finalizeBytes Common.Finalize.code 28 0x2135b4 0x97fff43e := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem finalize_w29 : WordOk finalizeBytes Common.Finalize.code 29 0x2135b8 0x38746aa8 := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem finalize_w30 : WordOk finalizeBytes Common.Finalize.code 30 0x2135bc 0x52000108 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem finalize_w31 : WordOk finalizeBytes Common.Finalize.code 31 0x2135c0 0x38346aa8 := by
  word_ok (apply Encodes.strb_reg .UXTX .E0)

set_option maxRecDepth 100000 in
theorem finalize_w32 : WordOk finalizeBytes Common.Finalize.code 32 0x2135c4 0xa94003e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w33 : WordOk finalizeBytes Common.Finalize.code 33 0x2135c8 0x385ff3a9 := by
  word_ok (apply Encodes.ldurb)

set_option maxRecDepth 100000 in
theorem finalize_w34 : WordOk finalizeBytes Common.Finalize.code 34 0x2135cc 0xa977afaa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w35 : WordOk finalizeBytes Common.Finalize.code 35 0x2135d0 0xf85c83a1 := by
  word_ok (apply Encodes.ldur64)

set_option maxRecDepth 100000 in
theorem finalize_w36 : WordOk finalizeBytes Common.Finalize.code 36 0x2135d4 0xa978b7ac := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w37 : WordOk finalizeBytes Common.Finalize.code 37 0x2135d8 0x52190129 := by
  word_ok (apply Encodes.eor_imm _)

set_option maxRecDepth 100000 in
theorem finalize_w38 : WordOk finalizeBytes Common.Finalize.code 38 0x2135dc 0xa979bfae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w39 : WordOk finalizeBytes Common.Finalize.code 39 0x2135e0 0x381ff3a9 := by
  word_ok (apply Encodes.sturb)

set_option maxRecDepth 100000 in
theorem finalize_w40 : WordOk finalizeBytes Common.Finalize.code 40 0x2135e4 0xca0a0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w41 : WordOk finalizeBytes Common.Finalize.code 41 0x2135e8 0xca0b000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w42 : WordOk finalizeBytes Common.Finalize.code 42 0x2135ec 0xa94103ea := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w43 : WordOk finalizeBytes Common.Finalize.code 43 0x2135f0 0xa9002fe8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w44 : WordOk finalizeBytes Common.Finalize.code 44 0x2135f4 0xa97ac7b0 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w45 : WordOk finalizeBytes Common.Finalize.code 45 0x2135f8 0xa97bcba9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w46 : WordOk finalizeBytes Common.Finalize.code 46 0x2135fc 0xca0c0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w47 : WordOk finalizeBytes Common.Finalize.code 47 0x213600 0xa94233ea := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w48 : WordOk finalizeBytes Common.Finalize.code 48 0x213604 0xca0d000b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w49 : WordOk finalizeBytes Common.Finalize.code 49 0x213608 0x910003e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem finalize_w50 : WordOk finalizeBytes Common.Finalize.code 50 0x21360c 0xa9012fe8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w51 : WordOk finalizeBytes Common.Finalize.code 51 0x213610 0xca0e0148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w52 : WordOk finalizeBytes Common.Finalize.code 52 0x213614 0xca0f018b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w53 : WordOk finalizeBytes Common.Finalize.code 53 0x213618 0xa94333ea := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w54 : WordOk finalizeBytes Common.Finalize.code 54 0x21361c 0xa9022fe8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w55 : WordOk finalizeBytes Common.Finalize.code 55 0x213620 0xca100148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w56 : WordOk finalizeBytes Common.Finalize.code 56 0x213624 0xa9442bed := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w57 : WordOk finalizeBytes Common.Finalize.code 57 0x213628 0xca11018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w58 : WordOk finalizeBytes Common.Finalize.code 58 0x21362c 0xa90333e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w59 : WordOk finalizeBytes Common.Finalize.code 59 0x213630 0xa97d23ae := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w60 : WordOk finalizeBytes Common.Finalize.code 60 0x213634 0xca0901a9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w61 : WordOk finalizeBytes Common.Finalize.code 61 0x213638 0xa9452fed := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem finalize_w62 : WordOk finalizeBytes Common.Finalize.code 62 0x21363c 0xca12014a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem finalize_w63 : WordOk finalizeBytes Common.Finalize.code 63 0x213640 0xa9042be9 := by
  word_ok (apply Encodes.stp64 none)

/-- Words 0 to 63. -/
theorem finalize_words0 :
    WordOk finalizeBytes Common.Finalize.code 0 0x213544 0xd10603ff ∧
    WordOk finalizeBytes Common.Finalize.code 1 0x213548 0xa9157bfd ∧
    WordOk finalizeBytes Common.Finalize.code 2 0x21354c 0xa91657fc ∧
    WordOk finalizeBytes Common.Finalize.code 3 0x213550 0xa9174ff4 ∧
    WordOk finalizeBytes Common.Finalize.code 4 0x213554 0x910543fd ∧
    WordOk finalizeBytes Common.Finalize.code 5 0x213558 0xaa0003f3 ∧
    WordOk finalizeBytes Common.Finalize.code 6 0x21355c 0x910003e0 ∧
    WordOk finalizeBytes Common.Finalize.code 7 0x213560 0x52801902 ∧
    WordOk finalizeBytes Common.Finalize.code 8 0x213564 0xaa0103f5 ∧
    WordOk finalizeBytes Common.Finalize.code 9 0x213568 0x97fff451 ∧
    WordOk finalizeBytes Common.Finalize.code 10 0x21356c 0xf940aab4 ∧
    WordOk finalizeBytes Common.Finalize.code 11 0x213570 0xf102269f ∧
    WordOk finalizeBytes Common.Finalize.code 12 0x213574 0x540009c2 ∧
    WordOk finalizeBytes Common.Finalize.code 13 0x213578 0xf102229f ∧
    WordOk finalizeBytes Common.Finalize.code 14 0x21357c 0x54000a20 ∧
    WordOk finalizeBytes Common.Finalize.code 15 0x213580 0xd10223a0 ∧
    WordOk finalizeBytes Common.Finalize.code 16 0x213584 0x910322a1 ∧
    WordOk finalizeBytes Common.Finalize.code 17 0x213588 0xaa1403e2 ∧
    WordOk finalizeBytes Common.Finalize.code 18 0x21358c 0xa93f7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 19 0x213590 0xd10223b5 ∧
    WordOk finalizeBytes Common.Finalize.code 20 0x213594 0xa93e7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 21 0x213598 0xa93d7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 22 0x21359c 0xa93c7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 23 0x2135a0 0xa93b7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 24 0x2135a4 0xa93a7fbf ∧
    WordOk finalizeBytes Common.Finalize.code 25 0x2135a8 0xa9397fbf ∧
    WordOk finalizeBytes Common.Finalize.code 26 0x2135ac 0xa9387fbf ∧
    WordOk finalizeBytes Common.Finalize.code 27 0x2135b0 0xf81783bf ∧
    WordOk finalizeBytes Common.Finalize.code 28 0x2135b4 0x97fff43e ∧
    WordOk finalizeBytes Common.Finalize.code 29 0x2135b8 0x38746aa8 ∧
    WordOk finalizeBytes Common.Finalize.code 30 0x2135bc 0x52000108 ∧
    WordOk finalizeBytes Common.Finalize.code 31 0x2135c0 0x38346aa8 ∧
    WordOk finalizeBytes Common.Finalize.code 32 0x2135c4 0xa94003e8 ∧
    WordOk finalizeBytes Common.Finalize.code 33 0x2135c8 0x385ff3a9 ∧
    WordOk finalizeBytes Common.Finalize.code 34 0x2135cc 0xa977afaa ∧
    WordOk finalizeBytes Common.Finalize.code 35 0x2135d0 0xf85c83a1 ∧
    WordOk finalizeBytes Common.Finalize.code 36 0x2135d4 0xa978b7ac ∧
    WordOk finalizeBytes Common.Finalize.code 37 0x2135d8 0x52190129 ∧
    WordOk finalizeBytes Common.Finalize.code 38 0x2135dc 0xa979bfae ∧
    WordOk finalizeBytes Common.Finalize.code 39 0x2135e0 0x381ff3a9 ∧
    WordOk finalizeBytes Common.Finalize.code 40 0x2135e4 0xca0a0108 ∧
    WordOk finalizeBytes Common.Finalize.code 41 0x2135e8 0xca0b000b ∧
    WordOk finalizeBytes Common.Finalize.code 42 0x2135ec 0xa94103ea ∧
    WordOk finalizeBytes Common.Finalize.code 43 0x2135f0 0xa9002fe8 ∧
    WordOk finalizeBytes Common.Finalize.code 44 0x2135f4 0xa97ac7b0 ∧
    WordOk finalizeBytes Common.Finalize.code 45 0x2135f8 0xa97bcba9 ∧
    WordOk finalizeBytes Common.Finalize.code 46 0x2135fc 0xca0c0148 ∧
    WordOk finalizeBytes Common.Finalize.code 47 0x213600 0xa94233ea ∧
    WordOk finalizeBytes Common.Finalize.code 48 0x213604 0xca0d000b ∧
    WordOk finalizeBytes Common.Finalize.code 49 0x213608 0x910003e0 ∧
    WordOk finalizeBytes Common.Finalize.code 50 0x21360c 0xa9012fe8 ∧
    WordOk finalizeBytes Common.Finalize.code 51 0x213610 0xca0e0148 ∧
    WordOk finalizeBytes Common.Finalize.code 52 0x213614 0xca0f018b ∧
    WordOk finalizeBytes Common.Finalize.code 53 0x213618 0xa94333ea ∧
    WordOk finalizeBytes Common.Finalize.code 54 0x21361c 0xa9022fe8 ∧
    WordOk finalizeBytes Common.Finalize.code 55 0x213620 0xca100148 ∧
    WordOk finalizeBytes Common.Finalize.code 56 0x213624 0xa9442bed ∧
    WordOk finalizeBytes Common.Finalize.code 57 0x213628 0xca11018c ∧
    WordOk finalizeBytes Common.Finalize.code 58 0x21362c 0xa90333e8 ∧
    WordOk finalizeBytes Common.Finalize.code 59 0x213630 0xa97d23ae ∧
    WordOk finalizeBytes Common.Finalize.code 60 0x213634 0xca0901a9 ∧
    WordOk finalizeBytes Common.Finalize.code 61 0x213638 0xa9452fed ∧
    WordOk finalizeBytes Common.Finalize.code 62 0x21363c 0xca12014a ∧
    WordOk finalizeBytes Common.Finalize.code 63 0x213640 0xa9042be9 :=
  ⟨finalize_w0, finalize_w1, finalize_w2, finalize_w3, finalize_w4, finalize_w5, finalize_w6,
    finalize_w7, finalize_w8, finalize_w9, finalize_w10, finalize_w11, finalize_w12, finalize_w13,
    finalize_w14, finalize_w15, finalize_w16, finalize_w17, finalize_w18, finalize_w19,
    finalize_w20, finalize_w21, finalize_w22, finalize_w23, finalize_w24, finalize_w25,
    finalize_w26, finalize_w27, finalize_w28, finalize_w29, finalize_w30, finalize_w31,
    finalize_w32, finalize_w33, finalize_w34, finalize_w35, finalize_w36, finalize_w37,
    finalize_w38, finalize_w39, finalize_w40, finalize_w41, finalize_w42, finalize_w43,
    finalize_w44, finalize_w45, finalize_w46, finalize_w47, finalize_w48, finalize_w49,
    finalize_w50, finalize_w51, finalize_w52, finalize_w53, finalize_w54, finalize_w55,
    finalize_w56, finalize_w57, finalize_w58, finalize_w59, finalize_w60, finalize_w61,
    finalize_w62, finalize_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.finalize_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.finalize_words0
