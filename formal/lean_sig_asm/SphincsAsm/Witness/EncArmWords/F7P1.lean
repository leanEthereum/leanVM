module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 64 to 127 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w64 : WordOk wotsBytes Sphincs.WotsLeaf.code 64 0x2137d8 0xa919a3e9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w65 : WordOk wotsBytes Sphincs.WotsLeaf.code 65 0x2137dc 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w66 : WordOk wotsBytes Sphincs.WotsLeaf.code 66 0x2137e0 0x395c47ee := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w67 : WordOk wotsBytes Sphincs.WotsLeaf.code 67 0x2137e4 0x8b0b0149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w68 : WordOk wotsBytes Sphincs.WotsLeaf.code 68 0x2137e8 0xa9172fec := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w69 : WordOk wotsBytes Sphincs.WotsLeaf.code 69 0x2137ec 0x395c3beb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w70 : WordOk wotsBytes Sphincs.WotsLeaf.code 70 0x2137f0 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w71 : WordOk wotsBytes Sphincs.WotsLeaf.code 71 0x2137f4 0xf900cbea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w72 : WordOk wotsBytes Sphincs.WotsLeaf.code 72 0x2137f8 0x8b0d018a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w73 : WordOk wotsBytes Sphincs.WotsLeaf.code 73 0x2137fc 0xf900b7ed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w74 : WordOk wotsBytes Sphincs.WotsLeaf.code 74 0x213800 0x8b0b0149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w75 : WordOk wotsBytes Sphincs.WotsLeaf.code 75 0x213804 0x395c3fec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w76 : WordOk wotsBytes Sphincs.WotsLeaf.code 76 0x213808 0x395c43ed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w77 : WordOk wotsBytes Sphincs.WotsLeaf.code 77 0x21380c 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w78 : WordOk wotsBytes Sphincs.WotsLeaf.code 78 0x213810 0x395c4bea := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w79 : WordOk wotsBytes Sphincs.WotsLeaf.code 79 0x213814 0xa915afec := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w80 : WordOk wotsBytes Sphincs.WotsLeaf.code 80 0x213818 0x395c4feb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w81 : WordOk wotsBytes Sphincs.WotsLeaf.code 81 0x21381c 0x395c53ef := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w82 : WordOk wotsBytes Sphincs.WotsLeaf.code 82 0x213820 0x8b0d0189 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w83 : WordOk wotsBytes Sphincs.WotsLeaf.code 83 0x213824 0xa914b7ee := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w84 : WordOk wotsBytes Sphincs.WotsLeaf.code 84 0x213828 0x395c67f1 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w85 : WordOk wotsBytes Sphincs.WotsLeaf.code 85 0x21382c 0x8b0e0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w86 : WordOk wotsBytes Sphincs.WotsLeaf.code 86 0x213830 0x395c63ee := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w87 : WordOk wotsBytes Sphincs.WotsLeaf.code 87 0x213834 0x395c57f0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w88 : WordOk wotsBytes Sphincs.WotsLeaf.code 88 0x213838 0x8b0a0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w89 : WordOk wotsBytes Sphincs.WotsLeaf.code 89 0x21383c 0x395c6bf2 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w90 : WordOk wotsBytes Sphincs.WotsLeaf.code 90 0x213840 0x395c5bec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w91 : WordOk wotsBytes Sphincs.WotsLeaf.code 91 0x213844 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w92 : WordOk wotsBytes Sphincs.WotsLeaf.code 92 0x213848 0xa913abeb := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w93 : WordOk wotsBytes Sphincs.WotsLeaf.code 93 0x21384c 0x8b0f016a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w94 : WordOk wotsBytes Sphincs.WotsLeaf.code 94 0x213850 0x395c6fe0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w95 : WordOk wotsBytes Sphincs.WotsLeaf.code 95 0x213854 0x8b1101cb := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w96 : WordOk wotsBytes Sphincs.WotsLeaf.code 96 0x213858 0x8b10014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w97 : WordOk wotsBytes Sphincs.WotsLeaf.code 97 0x21385c 0x395c5fed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w98 : WordOk wotsBytes Sphincs.WotsLeaf.code 98 0x213860 0xa912bff0 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w99 : WordOk wotsBytes Sphincs.WotsLeaf.code 99 0x213864 0x8b12016b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w100 : WordOk wotsBytes Sphincs.WotsLeaf.code 100 0x213868 0x395c73ef := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w101 : WordOk wotsBytes Sphincs.WotsLeaf.code 101 0x21386c 0x395c7bf0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w102 : WordOk wotsBytes Sphincs.WotsLeaf.code 102 0x213870 0x8b0c0149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w103 : WordOk wotsBytes Sphincs.WotsLeaf.code 103 0x213874 0x395c7fe2 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w104 : WordOk wotsBytes Sphincs.WotsLeaf.code 104 0x213878 0x395c77e1 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w105 : WordOk wotsBytes Sphincs.WotsLeaf.code 105 0x21387c 0x8b00016a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w106 : WordOk wotsBytes Sphincs.WotsLeaf.code 106 0x213880 0xa910bbf1 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w107 : WordOk wotsBytes Sphincs.WotsLeaf.code 107 0x213884 0x395c83f1 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w108 : WordOk wotsBytes Sphincs.WotsLeaf.code 108 0x213888 0x8b0d0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w109 : WordOk wotsBytes Sphincs.WotsLeaf.code 109 0x21388c 0x8b0f014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w110 : WordOk wotsBytes Sphincs.WotsLeaf.code 110 0x213890 0x8b02020b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w111 : WordOk wotsBytes Sphincs.WotsLeaf.code 111 0x213894 0x395c87e3 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w112 : WordOk wotsBytes Sphincs.WotsLeaf.code 112 0x213898 0x395c97ee := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w113 : WordOk wotsBytes Sphincs.WotsLeaf.code 113 0x21389c 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w114 : WordOk wotsBytes Sphincs.WotsLeaf.code 114 0x2138a0 0x8b010149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w115 : WordOk wotsBytes Sphincs.WotsLeaf.code 115 0x2138a4 0x8b11016a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w116 : WordOk wotsBytes Sphincs.WotsLeaf.code 116 0x2138a8 0x395c9beb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w117 : WordOk wotsBytes Sphincs.WotsLeaf.code 117 0x2138ac 0xa90fcbe0 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w118 : WordOk wotsBytes Sphincs.WotsLeaf.code 118 0x2138b0 0x395c8bf2 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w119 : WordOk wotsBytes Sphincs.WotsLeaf.code 119 0x2138b4 0xa911b3ed := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w120 : WordOk wotsBytes Sphincs.WotsLeaf.code 120 0x2138b8 0x395c9fec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w121 : WordOk wotsBytes Sphincs.WotsLeaf.code 121 0x2138bc 0xa90ebfe1 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w122 : WordOk wotsBytes Sphincs.WotsLeaf.code 122 0x2138c0 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w123 : WordOk wotsBytes Sphincs.WotsLeaf.code 123 0x2138c4 0x8b030149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w124 : WordOk wotsBytes Sphincs.WotsLeaf.code 124 0x2138c8 0x395c8fef := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w125 : WordOk wotsBytes Sphincs.WotsLeaf.code 125 0x2138cc 0x395ca3ed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w126 : WordOk wotsBytes Sphincs.WotsLeaf.code 126 0x2138d0 0x8b0b01ca := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w127 : WordOk wotsBytes Sphincs.WotsLeaf.code 127 0x2138d4 0xa90dc3e2 := by
  word_ok (apply Encodes.stp64 none)

/-- Words 64 to 127. -/
theorem wots_words1 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 64 0x2137d8 0xa919a3e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 65 0x2137dc 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 66 0x2137e0 0x395c47ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 67 0x2137e4 0x8b0b0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 68 0x2137e8 0xa9172fec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 69 0x2137ec 0x395c3beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 70 0x2137f0 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 71 0x2137f4 0xf900cbea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 72 0x2137f8 0x8b0d018a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 73 0x2137fc 0xf900b7ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 74 0x213800 0x8b0b0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 75 0x213804 0x395c3fec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 76 0x213808 0x395c43ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 77 0x21380c 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 78 0x213810 0x395c4bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 79 0x213814 0xa915afec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 80 0x213818 0x395c4feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 81 0x21381c 0x395c53ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 82 0x213820 0x8b0d0189 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 83 0x213824 0xa914b7ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 84 0x213828 0x395c67f1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 85 0x21382c 0x8b0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 86 0x213830 0x395c63ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 87 0x213834 0x395c57f0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 88 0x213838 0x8b0a0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 89 0x21383c 0x395c6bf2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 90 0x213840 0x395c5bec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 91 0x213844 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 92 0x213848 0xa913abeb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 93 0x21384c 0x8b0f016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 94 0x213850 0x395c6fe0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 95 0x213854 0x8b1101cb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 96 0x213858 0x8b10014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 97 0x21385c 0x395c5fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 98 0x213860 0xa912bff0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 99 0x213864 0x8b12016b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 100 0x213868 0x395c73ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 101 0x21386c 0x395c7bf0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 102 0x213870 0x8b0c0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 103 0x213874 0x395c7fe2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 104 0x213878 0x395c77e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 105 0x21387c 0x8b00016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 106 0x213880 0xa910bbf1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 107 0x213884 0x395c83f1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 108 0x213888 0x8b0d0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 109 0x21388c 0x8b0f014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 110 0x213890 0x8b02020b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 111 0x213894 0x395c87e3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 112 0x213898 0x395c97ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 113 0x21389c 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 114 0x2138a0 0x8b010149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 115 0x2138a4 0x8b11016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 116 0x2138a8 0x395c9beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 117 0x2138ac 0xa90fcbe0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 118 0x2138b0 0x395c8bf2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 119 0x2138b4 0xa911b3ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 120 0x2138b8 0x395c9fec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 121 0x2138bc 0xa90ebfe1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 122 0x2138c0 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 123 0x2138c4 0x8b030149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 124 0x2138c8 0x395c8fef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 125 0x2138cc 0x395ca3ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 126 0x2138d0 0x8b0b01ca ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 127 0x2138d4 0xa90dc3e2 :=
  ⟨wots_w64, wots_w65, wots_w66, wots_w67, wots_w68, wots_w69, wots_w70, wots_w71, wots_w72,
    wots_w73, wots_w74, wots_w75, wots_w76, wots_w77, wots_w78, wots_w79, wots_w80, wots_w81,
    wots_w82, wots_w83, wots_w84, wots_w85, wots_w86, wots_w87, wots_w88, wots_w89, wots_w90,
    wots_w91, wots_w92, wots_w93, wots_w94, wots_w95, wots_w96, wots_w97, wots_w98, wots_w99,
    wots_w100, wots_w101, wots_w102, wots_w103, wots_w104, wots_w105, wots_w106, wots_w107,
    wots_w108, wots_w109, wots_w110, wots_w111, wots_w112, wots_w113, wots_w114, wots_w115,
    wots_w116, wots_w117, wots_w118, wots_w119, wots_w120, wots_w121, wots_w122, wots_w123,
    wots_w124, wots_w125, wots_w126, wots_w127⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words1
