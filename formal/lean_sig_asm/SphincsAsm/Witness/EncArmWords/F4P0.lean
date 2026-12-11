module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F4Bytes

/-!
# Words 0 to 63 of `Common.Update.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem update_w0 : WordOk updateBytes Common.Update.code 0 0x2133dc 0xa9bc7bfd := by
  word_ok (apply Encodes.stp64 (some .Pre))

set_option maxRecDepth 100000 in
theorem update_w1 : WordOk updateBytes Common.Update.code 1 0x2133e0 0xa9015ff8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w2 : WordOk updateBytes Common.Update.code 2 0x2133e4 0xa90257f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w3 : WordOk updateBytes Common.Update.code 3 0x2133e8 0xa9034ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w4 : WordOk updateBytes Common.Update.code 4 0x2133ec 0x910003fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem update_w5 : WordOk updateBytes Common.Update.code 5 0x2133f0 0xaa0003f4 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w6 : WordOk updateBytes Common.Update.code 6 0x2133f4 0xf940a800 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem update_w7 : WordOk updateBytes Common.Update.code 7 0x2133f8 0xaa0203f3 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w8 : WordOk updateBytes Common.Update.code 8 0x2133fc 0xaa0103f5 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w9 : WordOk updateBytes Common.Update.code 9 0x213400 0x91032297 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem update_w10 : WordOk updateBytes Common.Update.code 10 0x213404 0x52801118 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem update_w11 : WordOk updateBytes Common.Update.code 11 0x213408 0x14000004 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem update_w12 : WordOk updateBytes Common.Update.code 12 0x21340c 0xcb160273 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w13 : WordOk updateBytes Common.Update.code 13 0x213410 0x8b1602b5 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w14 : WordOk updateBytes Common.Update.code 14 0x213414 0xb4000873 := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem update_w15 : WordOk updateBytes Common.Update.code 15 0x213418 0xcb000308 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w16 : WordOk updateBytes Common.Update.code 16 0x21341c 0xeb08027f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w17 : WordOk updateBytes Common.Update.code 17 0x213420 0x9a883276 := by
  word_ok (apply Encodes.csel .CC)

set_option maxRecDepth 100000 in
theorem update_w18 : WordOk updateBytes Common.Update.code 18 0x213424 0x8b0002c1 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w19 : WordOk updateBytes Common.Update.code 19 0x213428 0xeb00003f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w20 : WordOk updateBytes Common.Update.code 20 0x21342c 0x54000863 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem update_w21 : WordOk updateBytes Common.Update.code 21 0x213430 0xf102243f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem update_w22 : WordOk updateBytes Common.Update.code 22 0x213434 0x54000822 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem update_w23 : WordOk updateBytes Common.Update.code 23 0x213438 0x8b0002e0 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w24 : WordOk updateBytes Common.Update.code 24 0x21343c 0xaa1503e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w25 : WordOk updateBytes Common.Update.code 25 0x213440 0xaa1603e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w26 : WordOk updateBytes Common.Update.code 26 0x213444 0x97fff49a := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem update_w27 : WordOk updateBytes Common.Update.code 27 0x213448 0xf940aa88 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem update_w28 : WordOk updateBytes Common.Update.code 28 0x21344c 0x8b160100 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w29 : WordOk updateBytes Common.Update.code 29 0x213450 0xf102201f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem update_w30 : WordOk updateBytes Common.Update.code 30 0x213454 0xf900aa80 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem update_w31 : WordOk updateBytes Common.Update.code 31 0x213458 0x54fffda1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem update_w32 : WordOk updateBytes Common.Update.code 32 0x21345c 0xa94ca688 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w33 : WordOk updateBytes Common.Update.code 33 0x213460 0xf9408e81 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem update_w34 : WordOk updateBytes Common.Update.code 34 0x213464 0xa9400290 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w35 : WordOk updateBytes Common.Update.code 35 0x213468 0xa94dae8a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w36 : WordOk updateBytes Common.Update.code 36 0x21346c 0xa94eb68c := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w37 : WordOk updateBytes Common.Update.code 37 0x213470 0xca080208 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w38 : WordOk updateBytes Common.Update.code 38 0x213474 0xca090009 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w39 : WordOk updateBytes Common.Update.code 39 0x213478 0xa9410290 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w40 : WordOk updateBytes Common.Update.code 40 0x21347c 0xa9002688 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w41 : WordOk updateBytes Common.Update.code 41 0x213480 0xa94fbe8e := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w42 : WordOk updateBytes Common.Update.code 42 0x213484 0xa950ca91 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w43 : WordOk updateBytes Common.Update.code 43 0x213488 0xca0a0208 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w44 : WordOk updateBytes Common.Update.code 44 0x21348c 0xca0b000a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w45 : WordOk updateBytes Common.Update.code 45 0x213490 0xaa1403e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w46 : WordOk updateBytes Common.Update.code 46 0x213494 0xa9422e89 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w47 : WordOk updateBytes Common.Update.code 47 0x213498 0xa9012a88 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w48 : WordOk updateBytes Common.Update.code 48 0x21349c 0xca0c0128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w49 : WordOk updateBytes Common.Update.code 49 0x2134a0 0xca0d016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w50 : WordOk updateBytes Common.Update.code 50 0x2134a4 0xa9432e89 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w51 : WordOk updateBytes Common.Update.code 51 0x2134a8 0xa9022a88 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w52 : WordOk updateBytes Common.Update.code 52 0x2134ac 0xa9452a8d := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w53 : WordOk updateBytes Common.Update.code 53 0x2134b0 0xca0e0128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w54 : WordOk updateBytes Common.Update.code 54 0x2134b4 0xa944268c := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w55 : WordOk updateBytes Common.Update.code 55 0x2134b8 0xca0f016b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w56 : WordOk updateBytes Common.Update.code 56 0x2134bc 0xca0101ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w57 : WordOk updateBytes Common.Update.code 57 0x2134c0 0xa9032e88 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w58 : WordOk updateBytes Common.Update.code 58 0x2134c4 0xa952228e := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w59 : WordOk updateBytes Common.Update.code 59 0x2134c8 0xca11018c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w60 : WordOk updateBytes Common.Update.code 60 0x2134cc 0xca120129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem update_w61 : WordOk updateBytes Common.Update.code 61 0x2134d0 0xa904268c := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem update_w62 : WordOk updateBytes Common.Update.code 62 0x2134d4 0xa946328b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem update_w63 : WordOk updateBytes Common.Update.code 63 0x2134d8 0xca0e014a := by
  word_ok (apply Encodes.eor_s .LSL)

/-- Words 0 to 63. -/
theorem update_words0 :
    WordOk updateBytes Common.Update.code 0 0x2133dc 0xa9bc7bfd ∧
    WordOk updateBytes Common.Update.code 1 0x2133e0 0xa9015ff8 ∧
    WordOk updateBytes Common.Update.code 2 0x2133e4 0xa90257f6 ∧
    WordOk updateBytes Common.Update.code 3 0x2133e8 0xa9034ff4 ∧
    WordOk updateBytes Common.Update.code 4 0x2133ec 0x910003fd ∧
    WordOk updateBytes Common.Update.code 5 0x2133f0 0xaa0003f4 ∧
    WordOk updateBytes Common.Update.code 6 0x2133f4 0xf940a800 ∧
    WordOk updateBytes Common.Update.code 7 0x2133f8 0xaa0203f3 ∧
    WordOk updateBytes Common.Update.code 8 0x2133fc 0xaa0103f5 ∧
    WordOk updateBytes Common.Update.code 9 0x213400 0x91032297 ∧
    WordOk updateBytes Common.Update.code 10 0x213404 0x52801118 ∧
    WordOk updateBytes Common.Update.code 11 0x213408 0x14000004 ∧
    WordOk updateBytes Common.Update.code 12 0x21340c 0xcb160273 ∧
    WordOk updateBytes Common.Update.code 13 0x213410 0x8b1602b5 ∧
    WordOk updateBytes Common.Update.code 14 0x213414 0xb4000873 ∧
    WordOk updateBytes Common.Update.code 15 0x213418 0xcb000308 ∧
    WordOk updateBytes Common.Update.code 16 0x21341c 0xeb08027f ∧
    WordOk updateBytes Common.Update.code 17 0x213420 0x9a883276 ∧
    WordOk updateBytes Common.Update.code 18 0x213424 0x8b0002c1 ∧
    WordOk updateBytes Common.Update.code 19 0x213428 0xeb00003f ∧
    WordOk updateBytes Common.Update.code 20 0x21342c 0x54000863 ∧
    WordOk updateBytes Common.Update.code 21 0x213430 0xf102243f ∧
    WordOk updateBytes Common.Update.code 22 0x213434 0x54000822 ∧
    WordOk updateBytes Common.Update.code 23 0x213438 0x8b0002e0 ∧
    WordOk updateBytes Common.Update.code 24 0x21343c 0xaa1503e1 ∧
    WordOk updateBytes Common.Update.code 25 0x213440 0xaa1603e2 ∧
    WordOk updateBytes Common.Update.code 26 0x213444 0x97fff49a ∧
    WordOk updateBytes Common.Update.code 27 0x213448 0xf940aa88 ∧
    WordOk updateBytes Common.Update.code 28 0x21344c 0x8b160100 ∧
    WordOk updateBytes Common.Update.code 29 0x213450 0xf102201f ∧
    WordOk updateBytes Common.Update.code 30 0x213454 0xf900aa80 ∧
    WordOk updateBytes Common.Update.code 31 0x213458 0x54fffda1 ∧
    WordOk updateBytes Common.Update.code 32 0x21345c 0xa94ca688 ∧
    WordOk updateBytes Common.Update.code 33 0x213460 0xf9408e81 ∧
    WordOk updateBytes Common.Update.code 34 0x213464 0xa9400290 ∧
    WordOk updateBytes Common.Update.code 35 0x213468 0xa94dae8a ∧
    WordOk updateBytes Common.Update.code 36 0x21346c 0xa94eb68c ∧
    WordOk updateBytes Common.Update.code 37 0x213470 0xca080208 ∧
    WordOk updateBytes Common.Update.code 38 0x213474 0xca090009 ∧
    WordOk updateBytes Common.Update.code 39 0x213478 0xa9410290 ∧
    WordOk updateBytes Common.Update.code 40 0x21347c 0xa9002688 ∧
    WordOk updateBytes Common.Update.code 41 0x213480 0xa94fbe8e ∧
    WordOk updateBytes Common.Update.code 42 0x213484 0xa950ca91 ∧
    WordOk updateBytes Common.Update.code 43 0x213488 0xca0a0208 ∧
    WordOk updateBytes Common.Update.code 44 0x21348c 0xca0b000a ∧
    WordOk updateBytes Common.Update.code 45 0x213490 0xaa1403e0 ∧
    WordOk updateBytes Common.Update.code 46 0x213494 0xa9422e89 ∧
    WordOk updateBytes Common.Update.code 47 0x213498 0xa9012a88 ∧
    WordOk updateBytes Common.Update.code 48 0x21349c 0xca0c0128 ∧
    WordOk updateBytes Common.Update.code 49 0x2134a0 0xca0d016a ∧
    WordOk updateBytes Common.Update.code 50 0x2134a4 0xa9432e89 ∧
    WordOk updateBytes Common.Update.code 51 0x2134a8 0xa9022a88 ∧
    WordOk updateBytes Common.Update.code 52 0x2134ac 0xa9452a8d ∧
    WordOk updateBytes Common.Update.code 53 0x2134b0 0xca0e0128 ∧
    WordOk updateBytes Common.Update.code 54 0x2134b4 0xa944268c ∧
    WordOk updateBytes Common.Update.code 55 0x2134b8 0xca0f016b ∧
    WordOk updateBytes Common.Update.code 56 0x2134bc 0xca0101ad ∧
    WordOk updateBytes Common.Update.code 57 0x2134c0 0xa9032e88 ∧
    WordOk updateBytes Common.Update.code 58 0x2134c4 0xa952228e ∧
    WordOk updateBytes Common.Update.code 59 0x2134c8 0xca11018c ∧
    WordOk updateBytes Common.Update.code 60 0x2134cc 0xca120129 ∧
    WordOk updateBytes Common.Update.code 61 0x2134d0 0xa904268c ∧
    WordOk updateBytes Common.Update.code 62 0x2134d4 0xa946328b ∧
    WordOk updateBytes Common.Update.code 63 0x2134d8 0xca0e014a :=
  ⟨update_w0, update_w1, update_w2, update_w3, update_w4, update_w5, update_w6, update_w7,
    update_w8, update_w9, update_w10, update_w11, update_w12, update_w13, update_w14, update_w15,
    update_w16, update_w17, update_w18, update_w19, update_w20, update_w21, update_w22, update_w23,
    update_w24, update_w25, update_w26, update_w27, update_w28, update_w29, update_w30, update_w31,
    update_w32, update_w33, update_w34, update_w35, update_w36, update_w37, update_w38, update_w39,
    update_w40, update_w41, update_w42, update_w43, update_w44, update_w45, update_w46, update_w47,
    update_w48, update_w49, update_w50, update_w51, update_w52, update_w53, update_w54, update_w55,
    update_w56, update_w57, update_w58, update_w59, update_w60, update_w61, update_w62, update_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.update_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.update_words0
