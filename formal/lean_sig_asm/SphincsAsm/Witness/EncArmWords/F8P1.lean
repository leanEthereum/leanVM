module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F8Bytes

/-!
# Words 64 to 91 of `Sphincs.TreeFold.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem tree_w64 : WordOk treeBytes Sphincs.TreeFold.code 64 0x214588 0x97fffb95 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem tree_w65 : WordOk treeBytes Sphincs.TreeFold.code 65 0x21458c 0x9102c3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w66 : WordOk treeBytes Sphincs.TreeFold.code 66 0x214590 0x910143e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w67 : WordOk treeBytes Sphincs.TreeFold.code 67 0x214594 0x52800482 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem tree_w68 : WordOk treeBytes Sphincs.TreeFold.code 68 0x214598 0x97fffb91 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem tree_w69 : WordOk treeBytes Sphincs.TreeFold.code 69 0x21459c 0x910243e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w70 : WordOk treeBytes Sphincs.TreeFold.code 70 0x2145a0 0x9102c3e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w71 : WordOk treeBytes Sphincs.TreeFold.code 71 0x2145a4 0x97fffbe8 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem tree_w72 : WordOk treeBytes Sphincs.TreeFold.code 72 0x2145a8 0xa94927e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w73 : WordOk treeBytes Sphincs.TreeFold.code 73 0x2145ac 0xeb17029f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem tree_w74 : WordOk treeBytes Sphincs.TreeFold.code 74 0x2145b0 0x794143ea := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w75 : WordOk treeBytes Sphincs.TreeFold.code 75 0x2145b4 0x91004ab5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w76 : WordOk treeBytes Sphincs.TreeFold.code 76 0x2145b8 0xa90127e8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w77 : WordOk treeBytes Sphincs.TreeFold.code 77 0x2145bc 0x790043ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w78 : WordOk treeBytes Sphincs.TreeFold.code 78 0x2145c0 0x54fff941 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem tree_w79 : WordOk treeBytes Sphincs.TreeFold.code 79 0x2145c4 0xa94127e8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w80 : WordOk treeBytes Sphincs.TreeFold.code 80 0x2145c8 0x794043ea := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w81 : WordOk treeBytes Sphincs.TreeFold.code 81 0x2145cc 0xf94007eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem tree_w82 : WordOk treeBytes Sphincs.TreeFold.code 82 0x2145d0 0xa9002568 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem tree_w83 : WordOk treeBytes Sphincs.TreeFold.code 83 0x2145d4 0x7900216a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem tree_w84 : WordOk treeBytes Sphincs.TreeFold.code 84 0x2145d8 0x910843ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem tree_w85 : WordOk treeBytes Sphincs.TreeFold.code 85 0x2145dc 0xa9454ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w86 : WordOk treeBytes Sphincs.TreeFold.code 86 0x2145e0 0xa94457f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w87 : WordOk treeBytes Sphincs.TreeFold.code 87 0x2145e4 0xa9435ff8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w88 : WordOk treeBytes Sphincs.TreeFold.code 88 0x2145e8 0xa94267fa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w89 : WordOk treeBytes Sphincs.TreeFold.code 89 0x2145ec 0xa9416ffc := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem tree_w90 : WordOk treeBytes Sphincs.TreeFold.code 90 0x2145f0 0xa8c67bfd := by
  word_ok (apply Encodes.ldp64 (some .Post))

set_option maxRecDepth 100000 in
theorem tree_w91 : WordOk treeBytes Sphincs.TreeFold.code 91 0x2145f4 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 64 to 91. -/
theorem tree_words1 :
    WordOk treeBytes Sphincs.TreeFold.code 64 0x214588 0x97fffb95 ∧
    WordOk treeBytes Sphincs.TreeFold.code 65 0x21458c 0x9102c3e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 66 0x214590 0x910143e1 ∧
    WordOk treeBytes Sphincs.TreeFold.code 67 0x214594 0x52800482 ∧
    WordOk treeBytes Sphincs.TreeFold.code 68 0x214598 0x97fffb91 ∧
    WordOk treeBytes Sphincs.TreeFold.code 69 0x21459c 0x910243e0 ∧
    WordOk treeBytes Sphincs.TreeFold.code 70 0x2145a0 0x9102c3e1 ∧
    WordOk treeBytes Sphincs.TreeFold.code 71 0x2145a4 0x97fffbe8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 72 0x2145a8 0xa94927e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 73 0x2145ac 0xeb17029f ∧
    WordOk treeBytes Sphincs.TreeFold.code 74 0x2145b0 0x794143ea ∧
    WordOk treeBytes Sphincs.TreeFold.code 75 0x2145b4 0x91004ab5 ∧
    WordOk treeBytes Sphincs.TreeFold.code 76 0x2145b8 0xa90127e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 77 0x2145bc 0x790043ea ∧
    WordOk treeBytes Sphincs.TreeFold.code 78 0x2145c0 0x54fff941 ∧
    WordOk treeBytes Sphincs.TreeFold.code 79 0x2145c4 0xa94127e8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 80 0x2145c8 0x794043ea ∧
    WordOk treeBytes Sphincs.TreeFold.code 81 0x2145cc 0xf94007eb ∧
    WordOk treeBytes Sphincs.TreeFold.code 82 0x2145d0 0xa9002568 ∧
    WordOk treeBytes Sphincs.TreeFold.code 83 0x2145d4 0x7900216a ∧
    WordOk treeBytes Sphincs.TreeFold.code 84 0x2145d8 0x910843ff ∧
    WordOk treeBytes Sphincs.TreeFold.code 85 0x2145dc 0xa9454ff4 ∧
    WordOk treeBytes Sphincs.TreeFold.code 86 0x2145e0 0xa94457f6 ∧
    WordOk treeBytes Sphincs.TreeFold.code 87 0x2145e4 0xa9435ff8 ∧
    WordOk treeBytes Sphincs.TreeFold.code 88 0x2145e8 0xa94267fa ∧
    WordOk treeBytes Sphincs.TreeFold.code 89 0x2145ec 0xa9416ffc ∧
    WordOk treeBytes Sphincs.TreeFold.code 90 0x2145f0 0xa8c67bfd ∧
    WordOk treeBytes Sphincs.TreeFold.code 91 0x2145f4 0xd65f03c0 :=
  ⟨tree_w64, tree_w65, tree_w66, tree_w67, tree_w68, tree_w69, tree_w70, tree_w71, tree_w72,
    tree_w73, tree_w74, tree_w75, tree_w76, tree_w77, tree_w78, tree_w79, tree_w80, tree_w81,
    tree_w82, tree_w83, tree_w84, tree_w85, tree_w86, tree_w87, tree_w88, tree_w89, tree_w90,
    tree_w91⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.tree_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.tree_words1
