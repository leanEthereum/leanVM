module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 256 to 319 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w256 : WordOk wotsBytes Sphincs.WotsLeaf.code 256 0x213ad8 0xb90193e8 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w257 : WordOk wotsBytes Sphincs.WotsLeaf.code 257 0x213adc 0xf940c7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w258 : WordOk wotsBytes Sphincs.WotsLeaf.code 258 0x213ae0 0x9106c3ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w259 : WordOk wotsBytes Sphincs.WotsLeaf.code 259 0x213ae4 0x3906dbf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w260 : WordOk wotsBytes Sphincs.WotsLeaf.code 260 0x213ae8 0xf940aff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w261 : WordOk wotsBytes Sphincs.WotsLeaf.code 261 0x213aec 0x39078bfb := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w262 : WordOk wotsBytes Sphincs.WotsLeaf.code 262 0x213af0 0x5280111b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w263 : WordOk wotsBytes Sphincs.WotsLeaf.code 263 0x213af4 0x3906dff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w264 : WordOk wotsBytes Sphincs.WotsLeaf.code 264 0x213af8 0xf940abf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w265 : WordOk wotsBytes Sphincs.WotsLeaf.code 265 0x213afc 0x390793ec := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w266 : WordOk wotsBytes Sphincs.WotsLeaf.code 266 0x213b00 0x5280024c := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w267 : WordOk wotsBytes Sphincs.WotsLeaf.code 267 0x213b04 0x3906e3f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w268 : WordOk wotsBytes Sphincs.WotsLeaf.code 268 0x213b08 0xf940a7f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w269 : WordOk wotsBytes Sphincs.WotsLeaf.code 269 0x213b0c 0x3907c3fa := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w270 : WordOk wotsBytes Sphincs.WotsLeaf.code 270 0x213b10 0x9131c3fa := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w271 : WordOk wotsBytes Sphincs.WotsLeaf.code 271 0x213b14 0x3906e7f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w272 : WordOk wotsBytes Sphincs.WotsLeaf.code 272 0x213b18 0xf940a3f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w273 : WordOk wotsBytes Sphincs.WotsLeaf.code 273 0x213b1c 0x390773f8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w274 : WordOk wotsBytes Sphincs.WotsLeaf.code 274 0x213b20 0x3906ebf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w275 : WordOk wotsBytes Sphincs.WotsLeaf.code 275 0x213b24 0xf9409ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w276 : WordOk wotsBytes Sphincs.WotsLeaf.code 276 0x213b28 0x390777f9 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w277 : WordOk wotsBytes Sphincs.WotsLeaf.code 277 0x213b2c 0x3906eff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w278 : WordOk wotsBytes Sphincs.WotsLeaf.code 278 0x213b30 0xf9409bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w279 : WordOk wotsBytes Sphincs.WotsLeaf.code 279 0x213b34 0x390787f7 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w280 : WordOk wotsBytes Sphincs.WotsLeaf.code 280 0x213b38 0x3906f3f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w281 : WordOk wotsBytes Sphincs.WotsLeaf.code 281 0x213b3c 0xf94097f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w282 : WordOk wotsBytes Sphincs.WotsLeaf.code 282 0x213b40 0x39078feb := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w283 : WordOk wotsBytes Sphincs.WotsLeaf.code 283 0x213b44 0x3906f7f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w284 : WordOk wotsBytes Sphincs.WotsLeaf.code 284 0x213b48 0xf94093f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w285 : WordOk wotsBytes Sphincs.WotsLeaf.code 285 0x213b4c 0x390797ee := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w286 : WordOk wotsBytes Sphincs.WotsLeaf.code 286 0x213b50 0x3906fbf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w287 : WordOk wotsBytes Sphincs.WotsLeaf.code 287 0x213b54 0xf9408ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w288 : WordOk wotsBytes Sphincs.WotsLeaf.code 288 0x213b58 0x39079be3 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w289 : WordOk wotsBytes Sphincs.WotsLeaf.code 289 0x213b5c 0x3906fff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w290 : WordOk wotsBytes Sphincs.WotsLeaf.code 290 0x213b60 0xf9408bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w291 : WordOk wotsBytes Sphincs.WotsLeaf.code 291 0x213b64 0x39079fe4 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w292 : WordOk wotsBytes Sphincs.WotsLeaf.code 292 0x213b68 0x390703f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w293 : WordOk wotsBytes Sphincs.WotsLeaf.code 293 0x213b6c 0xf94087f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w294 : WordOk wotsBytes Sphincs.WotsLeaf.code 294 0x213b70 0x3907a7fe := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w295 : WordOk wotsBytes Sphincs.WotsLeaf.code 295 0x213b74 0x390707f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w296 : WordOk wotsBytes Sphincs.WotsLeaf.code 296 0x213b78 0xf94083f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w297 : WordOk wotsBytes Sphincs.WotsLeaf.code 297 0x213b7c 0x3907afed := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w298 : WordOk wotsBytes Sphincs.WotsLeaf.code 298 0x213b80 0x39070bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w299 : WordOk wotsBytes Sphincs.WotsLeaf.code 299 0x213b84 0xf9407ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w300 : WordOk wotsBytes Sphincs.WotsLeaf.code 300 0x213b88 0x3907b3f0 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w301 : WordOk wotsBytes Sphincs.WotsLeaf.code 301 0x213b8c 0x39070ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w302 : WordOk wotsBytes Sphincs.WotsLeaf.code 302 0x213b90 0xf9407bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w303 : WordOk wotsBytes Sphincs.WotsLeaf.code 303 0x213b94 0x3907b7f2 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w304 : WordOk wotsBytes Sphincs.WotsLeaf.code 304 0x213b98 0x390713f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w305 : WordOk wotsBytes Sphincs.WotsLeaf.code 305 0x213b9c 0xf94077f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w306 : WordOk wotsBytes Sphincs.WotsLeaf.code 306 0x213ba0 0x3907bbe0 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w307 : WordOk wotsBytes Sphincs.WotsLeaf.code 307 0x213ba4 0x390717f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w308 : WordOk wotsBytes Sphincs.WotsLeaf.code 308 0x213ba8 0xf94073f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w309 : WordOk wotsBytes Sphincs.WotsLeaf.code 309 0x213bac 0x3907bfe1 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w310 : WordOk wotsBytes Sphincs.WotsLeaf.code 310 0x213bb0 0x39071bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w311 : WordOk wotsBytes Sphincs.WotsLeaf.code 311 0x213bb4 0xf9406ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w312 : WordOk wotsBytes Sphincs.WotsLeaf.code 312 0x213bb8 0x3907c7e5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w313 : WordOk wotsBytes Sphincs.WotsLeaf.code 313 0x213bbc 0x39071ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w314 : WordOk wotsBytes Sphincs.WotsLeaf.code 314 0x213bc0 0xf94067f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w315 : WordOk wotsBytes Sphincs.WotsLeaf.code 315 0x213bc4 0x3907cbe6 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w316 : WordOk wotsBytes Sphincs.WotsLeaf.code 316 0x213bc8 0x390723f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w317 : WordOk wotsBytes Sphincs.WotsLeaf.code 317 0x213bcc 0xf94063f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w318 : WordOk wotsBytes Sphincs.WotsLeaf.code 318 0x213bd0 0x3907cfe2 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w319 : WordOk wotsBytes Sphincs.WotsLeaf.code 319 0x213bd4 0x390727f5 := by
  word_ok (apply Encodes.strb_uimm)

/-- Words 256 to 319. -/
theorem wots_words4 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 256 0x213ad8 0xb90193e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 257 0x213adc 0xf940c7e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 258 0x213ae0 0x9106c3ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 259 0x213ae4 0x3906dbf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 260 0x213ae8 0xf940aff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 261 0x213aec 0x39078bfb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 262 0x213af0 0x5280111b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 263 0x213af4 0x3906dff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 264 0x213af8 0xf940abf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 265 0x213afc 0x390793ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 266 0x213b00 0x5280024c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 267 0x213b04 0x3906e3f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 268 0x213b08 0xf940a7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 269 0x213b0c 0x3907c3fa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 270 0x213b10 0x9131c3fa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 271 0x213b14 0x3906e7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 272 0x213b18 0xf940a3f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 273 0x213b1c 0x390773f8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 274 0x213b20 0x3906ebf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 275 0x213b24 0xf9409ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 276 0x213b28 0x390777f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 277 0x213b2c 0x3906eff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 278 0x213b30 0xf9409bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 279 0x213b34 0x390787f7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 280 0x213b38 0x3906f3f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 281 0x213b3c 0xf94097f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 282 0x213b40 0x39078feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 283 0x213b44 0x3906f7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 284 0x213b48 0xf94093f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 285 0x213b4c 0x390797ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 286 0x213b50 0x3906fbf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 287 0x213b54 0xf9408ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 288 0x213b58 0x39079be3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 289 0x213b5c 0x3906fff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 290 0x213b60 0xf9408bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 291 0x213b64 0x39079fe4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 292 0x213b68 0x390703f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 293 0x213b6c 0xf94087f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 294 0x213b70 0x3907a7fe ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 295 0x213b74 0x390707f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 296 0x213b78 0xf94083f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 297 0x213b7c 0x3907afed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 298 0x213b80 0x39070bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 299 0x213b84 0xf9407ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 300 0x213b88 0x3907b3f0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 301 0x213b8c 0x39070ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 302 0x213b90 0xf9407bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 303 0x213b94 0x3907b7f2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 304 0x213b98 0x390713f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 305 0x213b9c 0xf94077f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 306 0x213ba0 0x3907bbe0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 307 0x213ba4 0x390717f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 308 0x213ba8 0xf94073f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 309 0x213bac 0x3907bfe1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 310 0x213bb0 0x39071bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 311 0x213bb4 0xf9406ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 312 0x213bb8 0x3907c7e5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 313 0x213bbc 0x39071ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 314 0x213bc0 0xf94067f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 315 0x213bc4 0x3907cbe6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 316 0x213bc8 0x390723f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 317 0x213bcc 0xf94063f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 318 0x213bd0 0x3907cfe2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 319 0x213bd4 0x390727f5 :=
  ⟨wots_w256, wots_w257, wots_w258, wots_w259, wots_w260, wots_w261, wots_w262, wots_w263,
    wots_w264, wots_w265, wots_w266, wots_w267, wots_w268, wots_w269, wots_w270, wots_w271,
    wots_w272, wots_w273, wots_w274, wots_w275, wots_w276, wots_w277, wots_w278, wots_w279,
    wots_w280, wots_w281, wots_w282, wots_w283, wots_w284, wots_w285, wots_w286, wots_w287,
    wots_w288, wots_w289, wots_w290, wots_w291, wots_w292, wots_w293, wots_w294, wots_w295,
    wots_w296, wots_w297, wots_w298, wots_w299, wots_w300, wots_w301, wots_w302, wots_w303,
    wots_w304, wots_w305, wots_w306, wots_w307, wots_w308, wots_w309, wots_w310, wots_w311,
    wots_w312, wots_w313, wots_w314, wots_w315, wots_w316, wots_w317, wots_w318, wots_w319⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words4
