module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 320 to 383 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w320 : WordOk wotsBytes Sphincs.WotsLeaf.code 320 0x213bd8 0xf9405ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w321 : WordOk wotsBytes Sphincs.WotsLeaf.code 321 0x213bdc 0x3907d3f1 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w322 : WordOk wotsBytes Sphincs.WotsLeaf.code 322 0x213be0 0x39072bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w323 : WordOk wotsBytes Sphincs.WotsLeaf.code 323 0x213be4 0xf9404ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w324 : WordOk wotsBytes Sphincs.WotsLeaf.code 324 0x213be8 0x3907d7ef := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w325 : WordOk wotsBytes Sphincs.WotsLeaf.code 325 0x213bec 0x39072ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w326 : WordOk wotsBytes Sphincs.WotsLeaf.code 326 0x213bf0 0xf9404bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w327 : WordOk wotsBytes Sphincs.WotsLeaf.code 327 0x213bf4 0x3907dbe9 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w328 : WordOk wotsBytes Sphincs.WotsLeaf.code 328 0x213bf8 0x390733f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w329 : WordOk wotsBytes Sphincs.WotsLeaf.code 329 0x213bfc 0xf9406bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w330 : WordOk wotsBytes Sphincs.WotsLeaf.code 330 0x213c00 0x3907dffc := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w331 : WordOk wotsBytes Sphincs.WotsLeaf.code 331 0x213c04 0x390737f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w332 : WordOk wotsBytes Sphincs.WotsLeaf.code 332 0x213c08 0xf9405bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w333 : WordOk wotsBytes Sphincs.WotsLeaf.code 333 0x213c0c 0x39073bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w334 : WordOk wotsBytes Sphincs.WotsLeaf.code 334 0x213c10 0xf94057f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w335 : WordOk wotsBytes Sphincs.WotsLeaf.code 335 0x213c14 0x39073ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w336 : WordOk wotsBytes Sphincs.WotsLeaf.code 336 0x213c18 0xf94053f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w337 : WordOk wotsBytes Sphincs.WotsLeaf.code 337 0x213c1c 0x390743f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w338 : WordOk wotsBytes Sphincs.WotsLeaf.code 338 0x213c20 0xf94047f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w339 : WordOk wotsBytes Sphincs.WotsLeaf.code 339 0x213c24 0x390747f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w340 : WordOk wotsBytes Sphincs.WotsLeaf.code 340 0x213c28 0xf9403bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w341 : WordOk wotsBytes Sphincs.WotsLeaf.code 341 0x213c2c 0x39074bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w342 : WordOk wotsBytes Sphincs.WotsLeaf.code 342 0x213c30 0xf9402ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w343 : WordOk wotsBytes Sphincs.WotsLeaf.code 343 0x213c34 0x39074ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w344 : WordOk wotsBytes Sphincs.WotsLeaf.code 344 0x213c38 0xf9401bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w345 : WordOk wotsBytes Sphincs.WotsLeaf.code 345 0x213c3c 0x390753f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w346 : WordOk wotsBytes Sphincs.WotsLeaf.code 346 0x213c40 0xf94043f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w347 : WordOk wotsBytes Sphincs.WotsLeaf.code 347 0x213c44 0x390757f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w348 : WordOk wotsBytes Sphincs.WotsLeaf.code 348 0x213c48 0xf9403ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w349 : WordOk wotsBytes Sphincs.WotsLeaf.code 349 0x213c4c 0x39075bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w350 : WordOk wotsBytes Sphincs.WotsLeaf.code 350 0x213c50 0xf94037f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w351 : WordOk wotsBytes Sphincs.WotsLeaf.code 351 0x213c54 0x39075ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w352 : WordOk wotsBytes Sphincs.WotsLeaf.code 352 0x213c58 0xf94033f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w353 : WordOk wotsBytes Sphincs.WotsLeaf.code 353 0x213c5c 0x390763f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w354 : WordOk wotsBytes Sphincs.WotsLeaf.code 354 0x213c60 0xf9402bf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w355 : WordOk wotsBytes Sphincs.WotsLeaf.code 355 0x213c64 0x390767f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w356 : WordOk wotsBytes Sphincs.WotsLeaf.code 356 0x213c68 0xf94027f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w357 : WordOk wotsBytes Sphincs.WotsLeaf.code 357 0x213c6c 0x39076bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w358 : WordOk wotsBytes Sphincs.WotsLeaf.code 358 0x213c70 0xf94017f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w359 : WordOk wotsBytes Sphincs.WotsLeaf.code 359 0x213c74 0x39076ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w360 : WordOk wotsBytes Sphincs.WotsLeaf.code 360 0x213c78 0xf94023f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w361 : WordOk wotsBytes Sphincs.WotsLeaf.code 361 0x213c7c 0x39077bf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w362 : WordOk wotsBytes Sphincs.WotsLeaf.code 362 0x213c80 0xf9401ff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w363 : WordOk wotsBytes Sphincs.WotsLeaf.code 363 0x213c84 0x39077ff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w364 : WordOk wotsBytes Sphincs.WotsLeaf.code 364 0x213c88 0xf94013f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w365 : WordOk wotsBytes Sphincs.WotsLeaf.code 365 0x213c8c 0x390783f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w366 : WordOk wotsBytes Sphincs.WotsLeaf.code 366 0x213c90 0x14000010 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w367 : WordOk wotsBytes Sphincs.WotsLeaf.code 367 0x213c94 0x5280024c := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w368 : WordOk wotsBytes Sphincs.WotsLeaf.code 368 0x213c98 0x911c23e8 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w369 : WordOk wotsBytes Sphincs.WotsLeaf.code 369 0x213c9c 0xf9461fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w370 : WordOk wotsBytes Sphincs.WotsLeaf.code 370 0x213ca0 0x9b0c2268 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem wots_w371 : WordOk wotsBytes Sphincs.WotsLeaf.code 371 0x213ca4 0xf94623ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w372 : WordOk wotsBytes Sphincs.WotsLeaf.code 372 0x213ca8 0x795893eb := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w373 : WordOk wotsBytes Sphincs.WotsLeaf.code 373 0x213cac 0x91000667 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w374 : WordOk wotsBytes Sphincs.WotsLeaf.code 374 0x213cb0 0xa91fabe9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w375 : WordOk wotsBytes Sphincs.WotsLeaf.code 375 0x213cb4 0xf10120ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w376 : WordOk wotsBytes Sphincs.WotsLeaf.code 376 0x213cb8 0x790413eb := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w377 : WordOk wotsBytes Sphincs.WotsLeaf.code 377 0x213cbc 0xa9002909 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w378 : WordOk wotsBytes Sphincs.WotsLeaf.code 378 0x213cc0 0x9106c3ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w379 : WordOk wotsBytes Sphincs.WotsLeaf.code 379 0x213cc4 0x7900210b := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w380 : WordOk wotsBytes Sphincs.WotsLeaf.code 380 0x213cc8 0xf940c7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w381 : WordOk wotsBytes Sphincs.WotsLeaf.code 381 0x213ccc 0x54003400 := by
  word_ok (apply Encodes.b_cond .EQ)

set_option maxRecDepth 100000 in
theorem wots_w382 : WordOk wotsBytes Sphincs.WotsLeaf.code 382 0x213cd0 0x9b0c20e8 := by
  word_ok (apply Encodes.madd)

set_option maxRecDepth 100000 in
theorem wots_w383 : WordOk wotsBytes Sphincs.WotsLeaf.code 383 0x213cd4 0x3867695c := by
  word_ok (apply Encodes.ldrb_reg .UXTX .E0)

/-- Words 320 to 383. -/
theorem wots_words5 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 320 0x213bd8 0xf9405ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 321 0x213bdc 0x3907d3f1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 322 0x213be0 0x39072bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 323 0x213be4 0xf9404ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 324 0x213be8 0x3907d7ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 325 0x213bec 0x39072ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 326 0x213bf0 0xf9404bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 327 0x213bf4 0x3907dbe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 328 0x213bf8 0x390733f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 329 0x213bfc 0xf9406bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 330 0x213c00 0x3907dffc ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 331 0x213c04 0x390737f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 332 0x213c08 0xf9405bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 333 0x213c0c 0x39073bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 334 0x213c10 0xf94057f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 335 0x213c14 0x39073ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 336 0x213c18 0xf94053f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 337 0x213c1c 0x390743f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 338 0x213c20 0xf94047f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 339 0x213c24 0x390747f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 340 0x213c28 0xf9403bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 341 0x213c2c 0x39074bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 342 0x213c30 0xf9402ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 343 0x213c34 0x39074ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 344 0x213c38 0xf9401bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 345 0x213c3c 0x390753f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 346 0x213c40 0xf94043f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 347 0x213c44 0x390757f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 348 0x213c48 0xf9403ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 349 0x213c4c 0x39075bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 350 0x213c50 0xf94037f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 351 0x213c54 0x39075ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 352 0x213c58 0xf94033f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 353 0x213c5c 0x390763f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 354 0x213c60 0xf9402bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 355 0x213c64 0x390767f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 356 0x213c68 0xf94027f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 357 0x213c6c 0x39076bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 358 0x213c70 0xf94017f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 359 0x213c74 0x39076ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 360 0x213c78 0xf94023f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 361 0x213c7c 0x39077bf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 362 0x213c80 0xf9401ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 363 0x213c84 0x39077ff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 364 0x213c88 0xf94013f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 365 0x213c8c 0x390783f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 366 0x213c90 0x14000010 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 367 0x213c94 0x5280024c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 368 0x213c98 0x911c23e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 369 0x213c9c 0xf9461fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 370 0x213ca0 0x9b0c2268 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 371 0x213ca4 0xf94623ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 372 0x213ca8 0x795893eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 373 0x213cac 0x91000667 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 374 0x213cb0 0xa91fabe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 375 0x213cb4 0xf10120ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 376 0x213cb8 0x790413eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 377 0x213cbc 0xa9002909 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 378 0x213cc0 0x9106c3ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 379 0x213cc4 0x7900210b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 380 0x213cc8 0xf940c7e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 381 0x213ccc 0x54003400 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 382 0x213cd0 0x9b0c20e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 383 0x213cd4 0x3867695c :=
  ⟨wots_w320, wots_w321, wots_w322, wots_w323, wots_w324, wots_w325, wots_w326, wots_w327,
    wots_w328, wots_w329, wots_w330, wots_w331, wots_w332, wots_w333, wots_w334, wots_w335,
    wots_w336, wots_w337, wots_w338, wots_w339, wots_w340, wots_w341, wots_w342, wots_w343,
    wots_w344, wots_w345, wots_w346, wots_w347, wots_w348, wots_w349, wots_w350, wots_w351,
    wots_w352, wots_w353, wots_w354, wots_w355, wots_w356, wots_w357, wots_w358, wots_w359,
    wots_w360, wots_w361, wots_w362, wots_w363, wots_w364, wots_w365, wots_w366, wots_w367,
    wots_w368, wots_w369, wots_w370, wots_w371, wots_w372, wots_w373, wots_w374, wots_w375,
    wots_w376, wots_w377, wots_w378, wots_w379, wots_w380, wots_w381, wots_w382, wots_w383⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words5
