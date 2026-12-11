module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F3Bytes

/-!
# Words 128 to 191 of `Common.KeccakF.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem keccakF_w128 : WordOk keccakFBytes Common.KeccakF.code 128 0x213160 0x8a240231 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w129 : WordOk keccakFBytes Common.KeccakF.code 129 0x213164 0xf9002fe7 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w130 : WordOk keccakFBytes Common.KeccakF.code 130 0x213168 0xca0c00ac := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w131 : WordOk keccakFBytes Common.KeccakF.code 131 0x21316c 0xca01024f := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w132 : WordOk keccakFBytes Common.KeccakF.code 132 0x213170 0x8a2b01b2 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w133 : WordOk keccakFBytes Common.KeccakF.code 133 0x213174 0xca0c0225 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w134 : WordOk keccakFBytes Common.KeccakF.code 134 0x213178 0x8a2a0171 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w135 : WordOk keccakFBytes Common.KeccakF.code 135 0x21317c 0xca0a0244 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w136 : WordOk keccakFBytes Common.KeccakF.code 136 0x213180 0xca060221 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w137 : WordOk keccakFBytes Common.KeccakF.code 137 0x213184 0x8a2d01d1 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w138 : WordOk keccakFBytes Common.KeccakF.code 138 0x213188 0x8a26014a := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w139 : WordOk keccakFBytes Common.KeccakF.code 139 0x21318c 0xca0b0231 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w140 : WordOk keccakFBytes Common.KeccakF.code 140 0x213190 0x8a2e00cb := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w141 : WordOk keccakFBytes Common.KeccakF.code 141 0x213194 0xca0a01c6 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w142 : WordOk keccakFBytes Common.KeccakF.code 142 0x213198 0x8a29026e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w143 : WordOk keccakFBytes Common.KeccakF.code 143 0x21319c 0xca0d016c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w144 : WordOk keccakFBytes Common.KeccakF.code 144 0x2131a0 0xca0400eb := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w145 : WordOk keccakFBytes Common.KeccakF.code 145 0x2131a4 0xca1401c7 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w146 : WordOk keccakFBytes Common.KeccakF.code 146 0x2131a8 0x8a30028e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w147 : WordOk keccakFBytes Common.KeccakF.code 147 0x2131ac 0xa9048be1 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w148 : WordOk keccakFBytes Common.KeccakF.code 148 0x2131b0 0xca11004d := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w149 : WordOk keccakFBytes Common.KeccakF.code 149 0x2131b4 0xca1901c2 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w150 : WordOk keccakFBytes Common.KeccakF.code 150 0x2131b8 0x8a33032e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w151 : WordOk keccakFBytes Common.KeccakF.code 151 0x2131bc 0xa9030fe5 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w152 : WordOk keccakFBytes Common.KeccakF.code 152 0x2131c0 0xca0100aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w153 : WordOk keccakFBytes Common.KeccakF.code 153 0x2131c4 0x8a340132 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w154 : WordOk keccakFBytes Common.KeccakF.code 154 0x2131c8 0xca0e0125 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w155 : WordOk keccakFBytes Common.KeccakF.code 155 0x2131cc 0x8a200349 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w156 : WordOk keccakFBytes Common.KeccakF.code 156 0x2131d0 0xca100241 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w157 : WordOk keccakFBytes Common.KeccakF.code 157 0x2131d4 0x8a390210 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w158 : WordOk keccakFBytes Common.KeccakF.code 158 0x2131d8 0xca080132 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w159 : WordOk keccakFBytes Common.KeccakF.code 159 0x2131dc 0x8a3a02c9 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w160 : WordOk keccakFBytes Common.KeccakF.code 160 0x2131e0 0xca130210 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w161 : WordOk keccakFBytes Common.KeccakF.code 161 0x2131e4 0x8a3602ee := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w162 : WordOk keccakFBytes Common.KeccakF.code 162 0x2131e8 0xca000133 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w163 : WordOk keccakFBytes Common.KeccakF.code 163 0x2131ec 0x8a280009 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w164 : WordOk keccakFBytes Common.KeccakF.code 164 0x2131f0 0x8a370108 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w165 : WordOk keccakFBytes Common.KeccakF.code 165 0x2131f4 0xf90023f1 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w166 : WordOk keccakFBytes Common.KeccakF.code 166 0x2131f8 0xca0c0071 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w167 : WordOk keccakFBytes Common.KeccakF.code 167 0x2131fc 0xca1a01c3 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w168 : WordOk keccakFBytes Common.KeccakF.code 168 0x213200 0xca160119 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w169 : WordOk keccakFBytes Common.KeccakF.code 169 0x213204 0xca120208 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w170 : WordOk keccakFBytes Common.KeccakF.code 170 0x213208 0xca0902f4 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w171 : WordOk keccakFBytes Common.KeccakF.code 171 0x21320c 0xca130049 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w172 : WordOk keccakFBytes Common.KeccakF.code 172 0x213210 0xca080148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w173 : WordOk keccakFBytes Common.KeccakF.code 173 0x213214 0xca03002a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w174 : WordOk keccakFBytes Common.KeccakF.code 174 0x213218 0xca1400ae := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w175 : WordOk keccakFBytes Common.KeccakF.code 175 0x21321c 0xca0a01aa := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w176 : WordOk keccakFBytes Common.KeccakF.code 176 0x213220 0xca0601ed := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w177 : WordOk keccakFBytes Common.KeccakF.code 177 0x213224 0xca090169 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w178 : WordOk keccakFBytes Common.KeccakF.code 178 0x213228 0xca1900eb := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w179 : WordOk keccakFBytes Common.KeccakF.code 179 0x21322c 0xca0e01ad := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w180 : WordOk keccakFBytes Common.KeccakF.code 180 0x213230 0x8a3b02ae := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w181 : WordOk keccakFBytes Common.KeccakF.code 181 0x213234 0xca0b022b := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w182 : WordOk keccakFBytes Common.KeccakF.code 182 0x213238 0x8a3c03d1 := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w183 : WordOk keccakFBytes Common.KeccakF.code 183 0x21323c 0xca1801d7 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w184 : WordOk keccakFBytes Common.KeccakF.code 184 0x213240 0x8a35038e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w185 : WordOk keccakFBytes Common.KeccakF.code 185 0x213244 0xf90017f0 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w186 : WordOk keccakFBytes Common.KeccakF.code 186 0x213248 0xca150230 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w187 : WordOk keccakFBytes Common.KeccakF.code 187 0x21324c 0xca1b01d5 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w188 : WordOk keccakFBytes Common.KeccakF.code 188 0x213250 0x8a38036e := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w189 : WordOk keccakFBytes Common.KeccakF.code 189 0x213254 0xaa0f03f6 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w190 : WordOk keccakFBytes Common.KeccakF.code 190 0x213258 0xca0e03db := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w191 : WordOk keccakFBytes Common.KeccakF.code 191 0x21325c 0xf94037ee := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 128 to 191. -/
theorem keccakF_words2 :
    WordOk keccakFBytes Common.KeccakF.code 128 0x213160 0x8a240231 ∧
    WordOk keccakFBytes Common.KeccakF.code 129 0x213164 0xf9002fe7 ∧
    WordOk keccakFBytes Common.KeccakF.code 130 0x213168 0xca0c00ac ∧
    WordOk keccakFBytes Common.KeccakF.code 131 0x21316c 0xca01024f ∧
    WordOk keccakFBytes Common.KeccakF.code 132 0x213170 0x8a2b01b2 ∧
    WordOk keccakFBytes Common.KeccakF.code 133 0x213174 0xca0c0225 ∧
    WordOk keccakFBytes Common.KeccakF.code 134 0x213178 0x8a2a0171 ∧
    WordOk keccakFBytes Common.KeccakF.code 135 0x21317c 0xca0a0244 ∧
    WordOk keccakFBytes Common.KeccakF.code 136 0x213180 0xca060221 ∧
    WordOk keccakFBytes Common.KeccakF.code 137 0x213184 0x8a2d01d1 ∧
    WordOk keccakFBytes Common.KeccakF.code 138 0x213188 0x8a26014a ∧
    WordOk keccakFBytes Common.KeccakF.code 139 0x21318c 0xca0b0231 ∧
    WordOk keccakFBytes Common.KeccakF.code 140 0x213190 0x8a2e00cb ∧
    WordOk keccakFBytes Common.KeccakF.code 141 0x213194 0xca0a01c6 ∧
    WordOk keccakFBytes Common.KeccakF.code 142 0x213198 0x8a29026e ∧
    WordOk keccakFBytes Common.KeccakF.code 143 0x21319c 0xca0d016c ∧
    WordOk keccakFBytes Common.KeccakF.code 144 0x2131a0 0xca0400eb ∧
    WordOk keccakFBytes Common.KeccakF.code 145 0x2131a4 0xca1401c7 ∧
    WordOk keccakFBytes Common.KeccakF.code 146 0x2131a8 0x8a30028e ∧
    WordOk keccakFBytes Common.KeccakF.code 147 0x2131ac 0xa9048be1 ∧
    WordOk keccakFBytes Common.KeccakF.code 148 0x2131b0 0xca11004d ∧
    WordOk keccakFBytes Common.KeccakF.code 149 0x2131b4 0xca1901c2 ∧
    WordOk keccakFBytes Common.KeccakF.code 150 0x2131b8 0x8a33032e ∧
    WordOk keccakFBytes Common.KeccakF.code 151 0x2131bc 0xa9030fe5 ∧
    WordOk keccakFBytes Common.KeccakF.code 152 0x2131c0 0xca0100aa ∧
    WordOk keccakFBytes Common.KeccakF.code 153 0x2131c4 0x8a340132 ∧
    WordOk keccakFBytes Common.KeccakF.code 154 0x2131c8 0xca0e0125 ∧
    WordOk keccakFBytes Common.KeccakF.code 155 0x2131cc 0x8a200349 ∧
    WordOk keccakFBytes Common.KeccakF.code 156 0x2131d0 0xca100241 ∧
    WordOk keccakFBytes Common.KeccakF.code 157 0x2131d4 0x8a390210 ∧
    WordOk keccakFBytes Common.KeccakF.code 158 0x2131d8 0xca080132 ∧
    WordOk keccakFBytes Common.KeccakF.code 159 0x2131dc 0x8a3a02c9 ∧
    WordOk keccakFBytes Common.KeccakF.code 160 0x2131e0 0xca130210 ∧
    WordOk keccakFBytes Common.KeccakF.code 161 0x2131e4 0x8a3602ee ∧
    WordOk keccakFBytes Common.KeccakF.code 162 0x2131e8 0xca000133 ∧
    WordOk keccakFBytes Common.KeccakF.code 163 0x2131ec 0x8a280009 ∧
    WordOk keccakFBytes Common.KeccakF.code 164 0x2131f0 0x8a370108 ∧
    WordOk keccakFBytes Common.KeccakF.code 165 0x2131f4 0xf90023f1 ∧
    WordOk keccakFBytes Common.KeccakF.code 166 0x2131f8 0xca0c0071 ∧
    WordOk keccakFBytes Common.KeccakF.code 167 0x2131fc 0xca1a01c3 ∧
    WordOk keccakFBytes Common.KeccakF.code 168 0x213200 0xca160119 ∧
    WordOk keccakFBytes Common.KeccakF.code 169 0x213204 0xca120208 ∧
    WordOk keccakFBytes Common.KeccakF.code 170 0x213208 0xca0902f4 ∧
    WordOk keccakFBytes Common.KeccakF.code 171 0x21320c 0xca130049 ∧
    WordOk keccakFBytes Common.KeccakF.code 172 0x213210 0xca080148 ∧
    WordOk keccakFBytes Common.KeccakF.code 173 0x213214 0xca03002a ∧
    WordOk keccakFBytes Common.KeccakF.code 174 0x213218 0xca1400ae ∧
    WordOk keccakFBytes Common.KeccakF.code 175 0x21321c 0xca0a01aa ∧
    WordOk keccakFBytes Common.KeccakF.code 176 0x213220 0xca0601ed ∧
    WordOk keccakFBytes Common.KeccakF.code 177 0x213224 0xca090169 ∧
    WordOk keccakFBytes Common.KeccakF.code 178 0x213228 0xca1900eb ∧
    WordOk keccakFBytes Common.KeccakF.code 179 0x21322c 0xca0e01ad ∧
    WordOk keccakFBytes Common.KeccakF.code 180 0x213230 0x8a3b02ae ∧
    WordOk keccakFBytes Common.KeccakF.code 181 0x213234 0xca0b022b ∧
    WordOk keccakFBytes Common.KeccakF.code 182 0x213238 0x8a3c03d1 ∧
    WordOk keccakFBytes Common.KeccakF.code 183 0x21323c 0xca1801d7 ∧
    WordOk keccakFBytes Common.KeccakF.code 184 0x213240 0x8a35038e ∧
    WordOk keccakFBytes Common.KeccakF.code 185 0x213244 0xf90017f0 ∧
    WordOk keccakFBytes Common.KeccakF.code 186 0x213248 0xca150230 ∧
    WordOk keccakFBytes Common.KeccakF.code 187 0x21324c 0xca1b01d5 ∧
    WordOk keccakFBytes Common.KeccakF.code 188 0x213250 0x8a38036e ∧
    WordOk keccakFBytes Common.KeccakF.code 189 0x213254 0xaa0f03f6 ∧
    WordOk keccakFBytes Common.KeccakF.code 190 0x213258 0xca0e03db ∧
    WordOk keccakFBytes Common.KeccakF.code 191 0x21325c 0xf94037ee :=
  ⟨keccakF_w128, keccakF_w129, keccakF_w130, keccakF_w131, keccakF_w132, keccakF_w133, keccakF_w134,
    keccakF_w135, keccakF_w136, keccakF_w137, keccakF_w138, keccakF_w139, keccakF_w140,
    keccakF_w141, keccakF_w142, keccakF_w143, keccakF_w144, keccakF_w145, keccakF_w146,
    keccakF_w147, keccakF_w148, keccakF_w149, keccakF_w150, keccakF_w151, keccakF_w152,
    keccakF_w153, keccakF_w154, keccakF_w155, keccakF_w156, keccakF_w157, keccakF_w158,
    keccakF_w159, keccakF_w160, keccakF_w161, keccakF_w162, keccakF_w163, keccakF_w164,
    keccakF_w165, keccakF_w166, keccakF_w167, keccakF_w168, keccakF_w169, keccakF_w170,
    keccakF_w171, keccakF_w172, keccakF_w173, keccakF_w174, keccakF_w175, keccakF_w176,
    keccakF_w177, keccakF_w178, keccakF_w179, keccakF_w180, keccakF_w181, keccakF_w182,
    keccakF_w183, keccakF_w184, keccakF_w185, keccakF_w186, keccakF_w187, keccakF_w188,
    keccakF_w189, keccakF_w190, keccakF_w191⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.keccakF_words2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.keccakF_words2
