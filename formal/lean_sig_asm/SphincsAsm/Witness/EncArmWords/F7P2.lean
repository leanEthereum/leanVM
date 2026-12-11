module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 128 to 191 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w128 : WordOk wotsBytes Sphincs.WotsLeaf.code 128 0x2138d8 0x8b120129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w129 : WordOk wotsBytes Sphincs.WotsLeaf.code 129 0x2138dc 0x395c93f0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w130 : WordOk wotsBytes Sphincs.WotsLeaf.code 130 0x2138e0 0xa90b4beb := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w131 : WordOk wotsBytes Sphincs.WotsLeaf.code 131 0x2138e4 0x8b0c014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w132 : WordOk wotsBytes Sphincs.WotsLeaf.code 132 0x2138e8 0x395ca7eb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w133 : WordOk wotsBytes Sphincs.WotsLeaf.code 133 0x2138ec 0x8b0f0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w134 : WordOk wotsBytes Sphincs.WotsLeaf.code 134 0x2138f0 0xa90a33ed := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w135 : WordOk wotsBytes Sphincs.WotsLeaf.code 135 0x2138f4 0x8b0d014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w136 : WordOk wotsBytes Sphincs.WotsLeaf.code 136 0x2138f8 0x395cabed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w137 : WordOk wotsBytes Sphincs.WotsLeaf.code 137 0x2138fc 0x395cbbec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w138 : WordOk wotsBytes Sphincs.WotsLeaf.code 138 0x213900 0x8b100129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w139 : WordOk wotsBytes Sphincs.WotsLeaf.code 139 0x213904 0xf90047eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w140 : WordOk wotsBytes Sphincs.WotsLeaf.code 140 0x213908 0x8b0b014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w141 : WordOk wotsBytes Sphincs.WotsLeaf.code 141 0x21390c 0x395cb7eb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w142 : WordOk wotsBytes Sphincs.WotsLeaf.code 142 0x213910 0xf9006bee := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w143 : WordOk wotsBytes Sphincs.WotsLeaf.code 143 0x213914 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w144 : WordOk wotsBytes Sphincs.WotsLeaf.code 144 0x213918 0x8b0d0149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w145 : WordOk wotsBytes Sphincs.WotsLeaf.code 145 0x21391c 0xa90733ed := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w146 : WordOk wotsBytes Sphincs.WotsLeaf.code 146 0x213920 0x395cbfed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w147 : WordOk wotsBytes Sphincs.WotsLeaf.code 147 0x213924 0x395cc3ee := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w148 : WordOk wotsBytes Sphincs.WotsLeaf.code 148 0x213928 0xa9093ff0 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w149 : WordOk wotsBytes Sphincs.WotsLeaf.code 149 0x21392c 0x395cafef := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w150 : WordOk wotsBytes Sphincs.WotsLeaf.code 150 0x213930 0x8b0c016a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w151 : WordOk wotsBytes Sphincs.WotsLeaf.code 151 0x213934 0xf90043eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w152 : WordOk wotsBytes Sphincs.WotsLeaf.code 152 0x213938 0x8b0d014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w153 : WordOk wotsBytes Sphincs.WotsLeaf.code 153 0x21393c 0x395cc7eb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w154 : WordOk wotsBytes Sphincs.WotsLeaf.code 154 0x213940 0xa90637ee := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w155 : WordOk wotsBytes Sphincs.WotsLeaf.code 155 0x213944 0x395cb3ed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w156 : WordOk wotsBytes Sphincs.WotsLeaf.code 156 0x213948 0x8b0f0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w157 : WordOk wotsBytes Sphincs.WotsLeaf.code 157 0x21394c 0x8b0e014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w158 : WordOk wotsBytes Sphincs.WotsLeaf.code 158 0x213950 0x395ccbec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w159 : WordOk wotsBytes Sphincs.WotsLeaf.code 159 0x213954 0xa9053feb := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w160 : WordOk wotsBytes Sphincs.WotsLeaf.code 160 0x213958 0xf9001bed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w161 : WordOk wotsBytes Sphincs.WotsLeaf.code 161 0x21395c 0x8b0d0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w162 : WordOk wotsBytes Sphincs.WotsLeaf.code 162 0x213960 0x8b0b014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w163 : WordOk wotsBytes Sphincs.WotsLeaf.code 163 0x213964 0x395ccfed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w164 : WordOk wotsBytes Sphincs.WotsLeaf.code 164 0x213968 0xf90027ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w165 : WordOk wotsBytes Sphincs.WotsLeaf.code 165 0x21396c 0x8b0c014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w166 : WordOk wotsBytes Sphincs.WotsLeaf.code 166 0x213970 0x395cdbeb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w167 : WordOk wotsBytes Sphincs.WotsLeaf.code 167 0x213974 0x395cdfec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w168 : WordOk wotsBytes Sphincs.WotsLeaf.code 168 0x213978 0x395cd3f8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w169 : WordOk wotsBytes Sphincs.WotsLeaf.code 169 0x21397c 0xf90017ed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w170 : WordOk wotsBytes Sphincs.WotsLeaf.code 170 0x213980 0x8b0d014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w171 : WordOk wotsBytes Sphincs.WotsLeaf.code 171 0x213984 0x395ce3ed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w172 : WordOk wotsBytes Sphincs.WotsLeaf.code 172 0x213988 0x395cd7f9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w173 : WordOk wotsBytes Sphincs.WotsLeaf.code 173 0x21398c 0x395ce7f7 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w174 : WordOk wotsBytes Sphincs.WotsLeaf.code 174 0x213990 0xa903afec := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w175 : WordOk wotsBytes Sphincs.WotsLeaf.code 175 0x213994 0x8b0c016b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w176 : WordOk wotsBytes Sphincs.WotsLeaf.code 176 0x213998 0x8b18014a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w177 : WordOk wotsBytes Sphincs.WotsLeaf.code 177 0x21399c 0x395cebfb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w178 : WordOk wotsBytes Sphincs.WotsLeaf.code 178 0x2139a0 0x8b0d016b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w179 : WordOk wotsBytes Sphincs.WotsLeaf.code 179 0x2139a4 0x8b090108 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w180 : WordOk wotsBytes Sphincs.WotsLeaf.code 180 0x2139a8 0x8b190149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w181 : WordOk wotsBytes Sphincs.WotsLeaf.code 181 0x2139ac 0x8b17016a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w182 : WordOk wotsBytes Sphincs.WotsLeaf.code 182 0x2139b0 0x8b090113 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w183 : WordOk wotsBytes Sphincs.WotsLeaf.code 183 0x2139b4 0x395d03e8 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w184 : WordOk wotsBytes Sphincs.WotsLeaf.code 184 0x2139b8 0x395d07fe := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w185 : WordOk wotsBytes Sphincs.WotsLeaf.code 185 0x2139bc 0x8b1b0149 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w186 : WordOk wotsBytes Sphincs.WotsLeaf.code 186 0x2139c0 0x395cefeb := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w187 : WordOk wotsBytes Sphincs.WotsLeaf.code 187 0x2139c4 0x395d0bea := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w188 : WordOk wotsBytes Sphincs.WotsLeaf.code 188 0x2139c8 0xf90013ed := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w189 : WordOk wotsBytes Sphincs.WotsLeaf.code 189 0x2139cc 0x395cf3ec := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w190 : WordOk wotsBytes Sphincs.WotsLeaf.code 190 0x2139d0 0x395d0fed := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w191 : WordOk wotsBytes Sphincs.WotsLeaf.code 191 0x2139d4 0x8b1e010f := by
  word_ok (apply Encodes.add_s .LSL)

/-- Words 128 to 191. -/
theorem wots_words2 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 128 0x2138d8 0x8b120129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 129 0x2138dc 0x395c93f0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 130 0x2138e0 0xa90b4beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 131 0x2138e4 0x8b0c014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 132 0x2138e8 0x395ca7eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 133 0x2138ec 0x8b0f0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 134 0x2138f0 0xa90a33ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 135 0x2138f4 0x8b0d014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 136 0x2138f8 0x395cabed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 137 0x2138fc 0x395cbbec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 138 0x213900 0x8b100129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 139 0x213904 0xf90047eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 140 0x213908 0x8b0b014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 141 0x21390c 0x395cb7eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 142 0x213910 0xf9006bee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 143 0x213914 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 144 0x213918 0x8b0d0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 145 0x21391c 0xa90733ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 146 0x213920 0x395cbfed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 147 0x213924 0x395cc3ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 148 0x213928 0xa9093ff0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 149 0x21392c 0x395cafef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 150 0x213930 0x8b0c016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 151 0x213934 0xf90043eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 152 0x213938 0x8b0d014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 153 0x21393c 0x395cc7eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 154 0x213940 0xa90637ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 155 0x213944 0x395cb3ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 156 0x213948 0x8b0f0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 157 0x21394c 0x8b0e014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 158 0x213950 0x395ccbec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 159 0x213954 0xa9053feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 160 0x213958 0xf9001bed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 161 0x21395c 0x8b0d0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 162 0x213960 0x8b0b014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 163 0x213964 0x395ccfed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 164 0x213968 0xf90027ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 165 0x21396c 0x8b0c014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 166 0x213970 0x395cdbeb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 167 0x213974 0x395cdfec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 168 0x213978 0x395cd3f8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 169 0x21397c 0xf90017ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 170 0x213980 0x8b0d014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 171 0x213984 0x395ce3ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 172 0x213988 0x395cd7f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 173 0x21398c 0x395ce7f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 174 0x213990 0xa903afec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 175 0x213994 0x8b0c016b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 176 0x213998 0x8b18014a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 177 0x21399c 0x395cebfb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 178 0x2139a0 0x8b0d016b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 179 0x2139a4 0x8b090108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 180 0x2139a8 0x8b190149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 181 0x2139ac 0x8b17016a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 182 0x2139b0 0x8b090113 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 183 0x2139b4 0x395d03e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 184 0x2139b8 0x395d07fe ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 185 0x2139bc 0x8b1b0149 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 186 0x2139c0 0x395cefeb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 187 0x2139c4 0x395d0bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 188 0x2139c8 0xf90013ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 189 0x2139cc 0x395cf3ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 190 0x2139d0 0x395d0fed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 191 0x2139d4 0x8b1e010f :=
  ⟨wots_w128, wots_w129, wots_w130, wots_w131, wots_w132, wots_w133, wots_w134, wots_w135,
    wots_w136, wots_w137, wots_w138, wots_w139, wots_w140, wots_w141, wots_w142, wots_w143,
    wots_w144, wots_w145, wots_w146, wots_w147, wots_w148, wots_w149, wots_w150, wots_w151,
    wots_w152, wots_w153, wots_w154, wots_w155, wots_w156, wots_w157, wots_w158, wots_w159,
    wots_w160, wots_w161, wots_w162, wots_w163, wots_w164, wots_w165, wots_w166, wots_w167,
    wots_w168, wots_w169, wots_w170, wots_w171, wots_w172, wots_w173, wots_w174, wots_w175,
    wots_w176, wots_w177, wots_w178, wots_w179, wots_w180, wots_w181, wots_w182, wots_w183,
    wots_w184, wots_w185, wots_w186, wots_w187, wots_w188, wots_w189, wots_w190, wots_w191⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words2
