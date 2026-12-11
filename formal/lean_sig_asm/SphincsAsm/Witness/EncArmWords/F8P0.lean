module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F8Bytes

/-!
# Words 0 to 63 of `Sphincs.TreeFold.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem tree_w0 : WordOk treeBytes Sphincs.TreeFold.code 0 0x214488 0xa9ba7bfd := by
  word_ok (apply Encodes.stp64 (some .Pre))

set_option maxRecDepth 100000 in
theorem tree_w1 : WordOk treeBytes Sphincs.TreeFold.code 1 0x21448c 0xa9016ffc := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w2 : WordOk treeBytes Sphincs.TreeFold.code 2 0x214490 0xa90267fa := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w3 : WordOk treeBytes Sphincs.TreeFold.code 3 0x214494 0xa9035ff8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w4 : WordOk treeBytes Sphincs.TreeFold.code 4 0x214498 0xa90457f6 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w5 : WordOk treeBytes Sphincs.TreeFold.code 5 0x21449c 0xa9054ff4 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w6 : WordOk treeBytes Sphincs.TreeFold.code 6 0x2144a0 0x910003fd := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w7 : WordOk treeBytes Sphincs.TreeFold.code 7 0x2144a4 0xd10843ff := by
  word_ok (apply Encodes.sub_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w8 : WordOk treeBytes Sphincs.TreeFold.code 8 0x2144a8 0xa9402468 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w9 : WordOk treeBytes Sphincs.TreeFold.code 9 0x2144ac 0xaa0503f4 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w10 : WordOk treeBytes Sphincs.TreeFold.code 10 0x2144b0 0x7940206a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w11 : WordOk treeBytes Sphincs.TreeFold.code 11 0x2144b4 0xb9401058 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem tree_w12 : WordOk treeBytes Sphincs.TreeFold.code 12 0x2144b8 0xaa0403f5 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w13 : WordOk treeBytes Sphincs.TreeFold.code 13 0x2144bc 0x3940005a := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem tree_w14 : WordOk treeBytes Sphincs.TreeFold.code 14 0x2144c0 0xaa0103f6 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w15 : WordOk treeBytes Sphincs.TreeFold.code 15 0x2144c4 0xaa1f03f7 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w16 : WordOk treeBytes Sphincs.TreeFold.code 16 0x2144c8 0xa900a3e0 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w17 : WordOk treeBytes Sphincs.TreeFold.code 17 0x2144cc 0xf9400448 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem tree_w18 : WordOk treeBytes Sphincs.TreeFold.code 18 0x2144d0 0x910143f9 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w19 : WordOk treeBytes Sphincs.TreeFold.code 19 0x2144d4 0x9100a3f3 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w20 : WordOk treeBytes Sphincs.TreeFold.code 20 0x2144d8 0x5280005c := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem tree_w21 : WordOk treeBytes Sphincs.TreeFold.code 21 0x2144dc 0xf9000fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem tree_w22 : WordOk treeBytes Sphincs.TreeFold.code 22 0x2144e0 0xdac00d1b := by
  word_ok (apply Encodes.rev_x)

set_option maxRecDepth 100000 in
theorem tree_w23 : WordOk treeBytes Sphincs.TreeFold.code 23 0x2144e4 0x790043ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w24 : WordOk treeBytes Sphincs.TreeFold.code 24 0x2144e8 0x5280002a := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem tree_w25 : WordOk treeBytes Sphincs.TreeFold.code 25 0x2144ec 0xa94127e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w26 : WordOk treeBytes Sphincs.TreeFold.code 26 0x2144f0 0x9ad7214a := by
  word_ok (apply Encodes.lslv)

set_option maxRecDepth 100000 in
theorem tree_w27 : WordOk treeBytes Sphincs.TreeFold.code 27 0x2144f4 0x794043eb := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w28 : WordOk treeBytes Sphincs.TreeFold.code 28 0x2144f8 0x9102c3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w29 : WordOk treeBytes Sphincs.TreeFold.code 29 0x2144fc 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w30 : WordOk treeBytes Sphincs.TreeFold.code 30 0x214500 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem tree_w31 : WordOk treeBytes Sphincs.TreeFold.code 31 0x214504 0x3901e3fa := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem tree_w32 : WordOk treeBytes Sphincs.TreeFold.code 32 0x214508 0xea18015f := by
  word_ok (apply Encodes.ands_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w33 : WordOk treeBytes Sphincs.TreeFold.code 33 0x21450c 0xa902a7e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w34 : WordOk treeBytes Sphincs.TreeFold.code 34 0x214510 0x790073eb := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w35 : WordOk treeBytes Sphincs.TreeFold.code 35 0x214514 0x9a950268 := by
  word_ok (apply Encodes.csel .EQ)

set_option maxRecDepth 100000 in
theorem tree_w36 : WordOk treeBytes Sphincs.TreeFold.code 36 0x214518 0x9a9302ab := by
  word_ok (apply Encodes.csel .EQ)

set_option maxRecDepth 100000 in
theorem tree_w37 : WordOk treeBytes Sphincs.TreeFold.code 37 0x21451c 0xa9402909 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w38 : WordOk treeBytes Sphincs.TreeFold.code 38 0x214520 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w39 : WordOk treeBytes Sphincs.TreeFold.code 39 0x214524 0xf80793fb := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem tree_w40 : WordOk treeBytes Sphincs.TreeFold.code 40 0x214528 0x7900c3e8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w41 : WordOk treeBytes Sphincs.TreeFold.code 41 0x21452c 0xa9052be9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w42 : WordOk treeBytes Sphincs.TreeFold.code 42 0x214530 0xa9402169 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w43 : WordOk treeBytes Sphincs.TreeFold.code 43 0x214534 0x390207fc := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem tree_w44 : WordOk treeBytes Sphincs.TreeFold.code 44 0x214538 0xb80823ff := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem tree_w45 : WordOk treeBytes Sphincs.TreeFold.code 45 0x21453c 0xf801a328 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem tree_w46 : WordOk treeBytes Sphincs.TreeFold.code 46 0x214540 0x9ad72708 := by
  word_ok (apply Encodes.lsrv)

set_option maxRecDepth 100000 in
theorem tree_w47 : WordOk treeBytes Sphincs.TreeFold.code 47 0x214544 0x910006f7 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w48 : WordOk treeBytes Sphincs.TreeFold.code 48 0x214548 0xf8012329 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem tree_w49 : WordOk treeBytes Sphincs.TreeFold.code 49 0x21454c 0x79402169 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w50 : WordOk treeBytes Sphincs.TreeFold.code 50 0x214550 0xd341fd08 := by
  word_ok (apply Encodes.ubfm)

set_option maxRecDepth 100000 in
theorem tree_w51 : WordOk treeBytes Sphincs.TreeFold.code 51 0x214554 0x78022329 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem tree_w52 : WordOk treeBytes Sphincs.TreeFold.code 52 0x214558 0x5ac00ae9 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem tree_w53 : WordOk treeBytes Sphincs.TreeFold.code 53 0x21455c 0x5ac00908 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem tree_w54 : WordOk treeBytes Sphincs.TreeFold.code 54 0x214560 0xb80863e9 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem tree_w55 : WordOk treeBytes Sphincs.TreeFold.code 55 0x214564 0xb808a3e8 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem tree_w56 : WordOk treeBytes Sphincs.TreeFold.code 56 0x214568 0x97fff064 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem tree_w57 : WordOk treeBytes Sphincs.TreeFold.code 57 0x21456c 0x9102c3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w58 : WordOk treeBytes Sphincs.TreeFold.code 58 0x214570 0xaa1603e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w59 : WordOk treeBytes Sphincs.TreeFold.code 59 0x214574 0x52800242 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem tree_w60 : WordOk treeBytes Sphincs.TreeFold.code 60 0x214578 0x97fffb99 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem tree_w61 : WordOk treeBytes Sphincs.TreeFold.code 61 0x21457c 0x9102c3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w62 : WordOk treeBytes Sphincs.TreeFold.code 62 0x214580 0x9101e3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w63 : WordOk treeBytes Sphincs.TreeFold.code 63 0x214584 0x528002c2 := by
  word_ok (apply Encodes.movz .LSL0)

/-- Words 0 to 63. -/
theorem tree_words0 :
    WordOk treeBytes Sphincs.TreeFold.code 0 0x214488 0xa9ba7bfd ∧
    WordOk treeBytes Sphincs.TreeFold.code 1 0x21448c 0xa9016ffc ∧
    WordOk treeBytes Sphincs.TreeFold.code 2 0x214490 0xa90267fa ∧
    WordOk treeBytes Sphincs.TreeFold.code 3 0x214494 0xa9035ff8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 4 0x214498 0xa90457f6 ∧
    WordOk treeBytes Sphincs.TreeFold.code 5 0x21449c 0xa9054ff4 ∧
    WordOk treeBytes Sphincs.TreeFold.code 6 0x2144a0 0x910003fd ∧
    WordOk treeBytes Sphincs.TreeFold.code 7 0x2144a4 0xd10843ff ∧
    WordOk treeBytes Sphincs.TreeFold.code 8 0x2144a8 0xa9402468 ∧
    WordOk treeBytes Sphincs.TreeFold.code 9 0x2144ac 0xaa0503f4 ∧
    WordOk treeBytes Sphincs.TreeFold.code 10 0x2144b0 0x7940206a ∧
    WordOk treeBytes Sphincs.TreeFold.code 11 0x2144b4 0xb9401058 ∧
    WordOk treeBytes Sphincs.TreeFold.code 12 0x2144b8 0xaa0403f5 ∧
    WordOk treeBytes Sphincs.TreeFold.code 13 0x2144bc 0x3940005a ∧
    WordOk treeBytes Sphincs.TreeFold.code 14 0x2144c0 0xaa0103f6 ∧
    WordOk treeBytes Sphincs.TreeFold.code 15 0x2144c4 0xaa1f03f7 ∧
    WordOk treeBytes Sphincs.TreeFold.code 16 0x2144c8 0xa900a3e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 17 0x2144cc 0xf9400448 ∧
    WordOk treeBytes Sphincs.TreeFold.code 18 0x2144d0 0x910143f9 ∧
    WordOk treeBytes Sphincs.TreeFold.code 19 0x2144d4 0x9100a3f3 ∧
    WordOk treeBytes Sphincs.TreeFold.code 20 0x2144d8 0x5280005c ∧
    WordOk treeBytes Sphincs.TreeFold.code 21 0x2144dc 0xf9000fe9 ∧
    WordOk treeBytes Sphincs.TreeFold.code 22 0x2144e0 0xdac00d1b ∧
    WordOk treeBytes Sphincs.TreeFold.code 23 0x2144e4 0x790043ea ∧
    WordOk treeBytes Sphincs.TreeFold.code 24 0x2144e8 0x5280002a ∧
    WordOk treeBytes Sphincs.TreeFold.code 25 0x2144ec 0xa94127e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 26 0x2144f0 0x9ad7214a ∧
    WordOk treeBytes Sphincs.TreeFold.code 27 0x2144f4 0x794043eb ∧
    WordOk treeBytes Sphincs.TreeFold.code 28 0x2144f8 0x9102c3e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 29 0x2144fc 0x2a1f03e1 ∧
    WordOk treeBytes Sphincs.TreeFold.code 30 0x214500 0x52802b02 ∧
    WordOk treeBytes Sphincs.TreeFold.code 31 0x214504 0x3901e3fa ∧
    WordOk treeBytes Sphincs.TreeFold.code 32 0x214508 0xea18015f ∧
    WordOk treeBytes Sphincs.TreeFold.code 33 0x21450c 0xa902a7e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 34 0x214510 0x790073eb ∧
    WordOk treeBytes Sphincs.TreeFold.code 35 0x214514 0x9a950268 ∧
    WordOk treeBytes Sphincs.TreeFold.code 36 0x214518 0x9a9302ab ∧
    WordOk treeBytes Sphincs.TreeFold.code 37 0x21451c 0xa9402909 ∧
    WordOk treeBytes Sphincs.TreeFold.code 38 0x214520 0x79402108 ∧
    WordOk treeBytes Sphincs.TreeFold.code 39 0x214524 0xf80793fb ∧
    WordOk treeBytes Sphincs.TreeFold.code 40 0x214528 0x7900c3e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 41 0x21452c 0xa9052be9 ∧
    WordOk treeBytes Sphincs.TreeFold.code 42 0x214530 0xa9402169 ∧
    WordOk treeBytes Sphincs.TreeFold.code 43 0x214534 0x390207fc ∧
    WordOk treeBytes Sphincs.TreeFold.code 44 0x214538 0xb80823ff ∧
    WordOk treeBytes Sphincs.TreeFold.code 45 0x21453c 0xf801a328 ∧
    WordOk treeBytes Sphincs.TreeFold.code 46 0x214540 0x9ad72708 ∧
    WordOk treeBytes Sphincs.TreeFold.code 47 0x214544 0x910006f7 ∧
    WordOk treeBytes Sphincs.TreeFold.code 48 0x214548 0xf8012329 ∧
    WordOk treeBytes Sphincs.TreeFold.code 49 0x21454c 0x79402169 ∧
    WordOk treeBytes Sphincs.TreeFold.code 50 0x214550 0xd341fd08 ∧
    WordOk treeBytes Sphincs.TreeFold.code 51 0x214554 0x78022329 ∧
    WordOk treeBytes Sphincs.TreeFold.code 52 0x214558 0x5ac00ae9 ∧
    WordOk treeBytes Sphincs.TreeFold.code 53 0x21455c 0x5ac00908 ∧
    WordOk treeBytes Sphincs.TreeFold.code 54 0x214560 0xb80863e9 ∧
    WordOk treeBytes Sphincs.TreeFold.code 55 0x214564 0xb808a3e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 56 0x214568 0x97fff064 ∧
    WordOk treeBytes Sphincs.TreeFold.code 57 0x21456c 0x9102c3e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 58 0x214570 0xaa1603e1 ∧
    WordOk treeBytes Sphincs.TreeFold.code 59 0x214574 0x52800242 ∧
    WordOk treeBytes Sphincs.TreeFold.code 60 0x214578 0x97fffb99 ∧
    WordOk treeBytes Sphincs.TreeFold.code 61 0x21457c 0x9102c3e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 62 0x214580 0x9101e3e1 ∧
    WordOk treeBytes Sphincs.TreeFold.code 63 0x214584 0x528002c2 :=
  ⟨tree_w0, tree_w1, tree_w2, tree_w3, tree_w4, tree_w5, tree_w6, tree_w7, tree_w8, tree_w9,
    tree_w10, tree_w11, tree_w12, tree_w13, tree_w14, tree_w15, tree_w16, tree_w17, tree_w18,
    tree_w19, tree_w20, tree_w21, tree_w22, tree_w23, tree_w24, tree_w25, tree_w26, tree_w27,
    tree_w28, tree_w29, tree_w30, tree_w31, tree_w32, tree_w33, tree_w34, tree_w35, tree_w36,
    tree_w37, tree_w38, tree_w39, tree_w40, tree_w41, tree_w42, tree_w43, tree_w44, tree_w45,
    tree_w46, tree_w47, tree_w48, tree_w49, tree_w50, tree_w51, tree_w52, tree_w53, tree_w54,
    tree_w55, tree_w56, tree_w57, tree_w58, tree_w59, tree_w60, tree_w61, tree_w62, tree_w63⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.tree_words0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.tree_words0
