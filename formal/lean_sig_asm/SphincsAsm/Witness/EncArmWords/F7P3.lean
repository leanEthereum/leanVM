module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 192 to 255 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w192 : WordOk wotsBytes Sphincs.WotsLeaf.code 192 0x2139d8 0x8b0b0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w193 : WordOk wotsBytes Sphincs.WotsLeaf.code 193 0x2139dc 0x395cf7ee := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w194 : WordOk wotsBytes Sphincs.WotsLeaf.code 194 0x2139e0 0x8b0a01ef := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w195 : WordOk wotsBytes Sphincs.WotsLeaf.code 195 0x2139e4 0x395d13f0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w196 : WordOk wotsBytes Sphincs.WotsLeaf.code 196 0x2139e8 0xa90c47e3 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w197 : WordOk wotsBytes Sphincs.WotsLeaf.code 197 0x2139ec 0x8b0c0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w198 : WordOk wotsBytes Sphincs.WotsLeaf.code 198 0x2139f0 0x8b0d01ef := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w199 : WordOk wotsBytes Sphincs.WotsLeaf.code 199 0x2139f4 0x395cfbe3 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w200 : WordOk wotsBytes Sphincs.WotsLeaf.code 200 0x2139f8 0x395d17f2 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w201 : WordOk wotsBytes Sphincs.WotsLeaf.code 201 0x2139fc 0x8b0e0129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w202 : WordOk wotsBytes Sphincs.WotsLeaf.code 202 0x213a00 0x8b1001ef := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w203 : WordOk wotsBytes Sphincs.WotsLeaf.code 203 0x213a04 0x395cffe4 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w204 : WordOk wotsBytes Sphincs.WotsLeaf.code 204 0x213a08 0x395d1be0 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w205 : WordOk wotsBytes Sphincs.WotsLeaf.code 205 0x213a0c 0x8b030129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w206 : WordOk wotsBytes Sphincs.WotsLeaf.code 206 0x213a10 0x8b1201ef := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w207 : WordOk wotsBytes Sphincs.WotsLeaf.code 207 0x213a14 0x395d1fe1 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w208 : WordOk wotsBytes Sphincs.WotsLeaf.code 208 0x213a18 0x8b040127 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w209 : WordOk wotsBytes Sphincs.WotsLeaf.code 209 0x213a1c 0x8b0001e9 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w210 : WordOk wotsBytes Sphincs.WotsLeaf.code 210 0x213a20 0x395d23fa := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w211 : WordOk wotsBytes Sphincs.WotsLeaf.code 211 0x213a24 0x395d2fe2 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w212 : WordOk wotsBytes Sphincs.WotsLeaf.code 212 0x213a28 0x395d33f1 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w213 : WordOk wotsBytes Sphincs.WotsLeaf.code 213 0x213a2c 0x8b010129 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w214 : WordOk wotsBytes Sphincs.WotsLeaf.code 214 0x213a30 0x395d27e5 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w215 : WordOk wotsBytes Sphincs.WotsLeaf.code 215 0x213a34 0x395d37ef := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w216 : WordOk wotsBytes Sphincs.WotsLeaf.code 216 0x213a38 0x8b1a013c := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w217 : WordOk wotsBytes Sphincs.WotsLeaf.code 217 0x213a3c 0x395d2be6 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w218 : WordOk wotsBytes Sphincs.WotsLeaf.code 218 0x213a40 0x395d3be9 := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w219 : WordOk wotsBytes Sphincs.WotsLeaf.code 219 0x213a44 0x8b110056 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w220 : WordOk wotsBytes Sphincs.WotsLeaf.code 220 0x213a48 0x8b050395 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w221 : WordOk wotsBytes Sphincs.WotsLeaf.code 221 0x213a4c 0x8b0f02d6 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w222 : WordOk wotsBytes Sphincs.WotsLeaf.code 222 0x213a50 0x395d3ffc := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w223 : WordOk wotsBytes Sphincs.WotsLeaf.code 223 0x213a54 0x8b070267 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w224 : WordOk wotsBytes Sphincs.WotsLeaf.code 224 0x213a58 0x8b0602b3 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w225 : WordOk wotsBytes Sphincs.WotsLeaf.code 225 0x213a5c 0x8b0902d5 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w226 : WordOk wotsBytes Sphincs.WotsLeaf.code 226 0x213a60 0x8b1300e7 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w227 : WordOk wotsBytes Sphincs.WotsLeaf.code 227 0x213a64 0x8b1c02b3 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w228 : WordOk wotsBytes Sphincs.WotsLeaf.code 228 0x213a68 0x8b1300e7 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w229 : WordOk wotsBytes Sphincs.WotsLeaf.code 229 0x213a6c 0xf10238ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w230 : WordOk wotsBytes Sphincs.WotsLeaf.code 230 0x213a70 0x54004521 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w231 : WordOk wotsBytes Sphincs.WotsLeaf.code 231 0x213a74 0xa959cff5 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w232 : WordOk wotsBytes Sphincs.WotsLeaf.code 232 0x213a78 0xaa1f03e7 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w233 : WordOk wotsBytes Sphincs.WotsLeaf.code 233 0x213a7c 0x3907a3e8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w234 : WordOk wotsBytes Sphincs.WotsLeaf.code 234 0x213a80 0x3907abea := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w235 : WordOk wotsBytes Sphincs.WotsLeaf.code 235 0x213a84 0x3906c7f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w236 : WordOk wotsBytes Sphincs.WotsLeaf.code 236 0x213a88 0xf940cbf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w237 : WordOk wotsBytes Sphincs.WotsLeaf.code 237 0x213a8c 0x3906c3f3 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w238 : WordOk wotsBytes Sphincs.WotsLeaf.code 238 0x213a90 0xf940d7f3 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w239 : WordOk wotsBytes Sphincs.WotsLeaf.code 239 0x213a94 0x3906cbf5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w240 : WordOk wotsBytes Sphincs.WotsLeaf.code 240 0x213a98 0xf940bff5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w241 : WordOk wotsBytes Sphincs.WotsLeaf.code 241 0x213a9c 0xf9400676 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w242 : WordOk wotsBytes Sphincs.WotsLeaf.code 242 0x213aa0 0xb9401268 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w243 : WordOk wotsBytes Sphincs.WotsLeaf.code 243 0x213aa4 0x3940026a := by
  word_ok (apply Encodes.ldrb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w244 : WordOk wotsBytes Sphincs.WotsLeaf.code 244 0x213aa8 0x3906cff5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w245 : WordOk wotsBytes Sphincs.WotsLeaf.code 245 0x213aac 0xf940bbf5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w246 : WordOk wotsBytes Sphincs.WotsLeaf.code 246 0x213ab0 0xb901a3ea := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w247 : WordOk wotsBytes Sphincs.WotsLeaf.code 247 0x213ab4 0xdac00eca := by
  word_ok (apply Encodes.rev_x)

set_option maxRecDepth 100000 in
theorem wots_w248 : WordOk wotsBytes Sphincs.WotsLeaf.code 248 0x213ab8 0x5ac00908 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem wots_w249 : WordOk wotsBytes Sphincs.WotsLeaf.code 249 0x213abc 0x3906d3f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w250 : WordOk wotsBytes Sphincs.WotsLeaf.code 250 0x213ac0 0xf940b7f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w251 : WordOk wotsBytes Sphincs.WotsLeaf.code 251 0x213ac4 0xf900cfea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w252 : WordOk wotsBytes Sphincs.WotsLeaf.code 252 0x213ac8 0x9107e3ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w253 : WordOk wotsBytes Sphincs.WotsLeaf.code 253 0x213acc 0x3906d7f5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w254 : WordOk wotsBytes Sphincs.WotsLeaf.code 254 0x213ad0 0xf940b3f5 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w255 : WordOk wotsBytes Sphincs.WotsLeaf.code 255 0x213ad4 0x91032156 := by
  word_ok (apply Encodes.add_imm .S0)

/-- Words 192 to 255. -/
theorem wots_words3 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 192 0x2139d8 0x8b0b0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 193 0x2139dc 0x395cf7ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 194 0x2139e0 0x8b0a01ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 195 0x2139e4 0x395d13f0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 196 0x2139e8 0xa90c47e3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 197 0x2139ec 0x8b0c0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 198 0x2139f0 0x8b0d01ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 199 0x2139f4 0x395cfbe3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 200 0x2139f8 0x395d17f2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 201 0x2139fc 0x8b0e0129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 202 0x213a00 0x8b1001ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 203 0x213a04 0x395cffe4 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 204 0x213a08 0x395d1be0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 205 0x213a0c 0x8b030129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 206 0x213a10 0x8b1201ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 207 0x213a14 0x395d1fe1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 208 0x213a18 0x8b040127 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 209 0x213a1c 0x8b0001e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 210 0x213a20 0x395d23fa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 211 0x213a24 0x395d2fe2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 212 0x213a28 0x395d33f1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 213 0x213a2c 0x8b010129 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 214 0x213a30 0x395d27e5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 215 0x213a34 0x395d37ef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 216 0x213a38 0x8b1a013c ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 217 0x213a3c 0x395d2be6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 218 0x213a40 0x395d3be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 219 0x213a44 0x8b110056 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 220 0x213a48 0x8b050395 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 221 0x213a4c 0x8b0f02d6 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 222 0x213a50 0x395d3ffc ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 223 0x213a54 0x8b070267 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 224 0x213a58 0x8b0602b3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 225 0x213a5c 0x8b0902d5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 226 0x213a60 0x8b1300e7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 227 0x213a64 0x8b1c02b3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 228 0x213a68 0x8b1300e7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 229 0x213a6c 0xf10238ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 230 0x213a70 0x54004521 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 231 0x213a74 0xa959cff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 232 0x213a78 0xaa1f03e7 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 233 0x213a7c 0x3907a3e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 234 0x213a80 0x3907abea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 235 0x213a84 0x3906c7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 236 0x213a88 0xf940cbf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 237 0x213a8c 0x3906c3f3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 238 0x213a90 0xf940d7f3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 239 0x213a94 0x3906cbf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 240 0x213a98 0xf940bff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 241 0x213a9c 0xf9400676 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 242 0x213aa0 0xb9401268 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 243 0x213aa4 0x3940026a ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 244 0x213aa8 0x3906cff5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 245 0x213aac 0xf940bbf5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 246 0x213ab0 0xb901a3ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 247 0x213ab4 0xdac00eca ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 248 0x213ab8 0x5ac00908 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 249 0x213abc 0x3906d3f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 250 0x213ac0 0xf940b7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 251 0x213ac4 0xf900cfea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 252 0x213ac8 0x9107e3ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 253 0x213acc 0x3906d7f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 254 0x213ad0 0xf940b3f5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 255 0x213ad4 0x91032156 :=
  ⟨wots_w192, wots_w193, wots_w194, wots_w195, wots_w196, wots_w197, wots_w198, wots_w199,
    wots_w200, wots_w201, wots_w202, wots_w203, wots_w204, wots_w205, wots_w206, wots_w207,
    wots_w208, wots_w209, wots_w210, wots_w211, wots_w212, wots_w213, wots_w214, wots_w215,
    wots_w216, wots_w217, wots_w218, wots_w219, wots_w220, wots_w221, wots_w222, wots_w223,
    wots_w224, wots_w225, wots_w226, wots_w227, wots_w228, wots_w229, wots_w230, wots_w231,
    wots_w232, wots_w233, wots_w234, wots_w235, wots_w236, wots_w237, wots_w238, wots_w239,
    wots_w240, wots_w241, wots_w242, wots_w243, wots_w244, wots_w245, wots_w246, wots_w247,
    wots_w248, wots_w249, wots_w250, wots_w251, wots_w252, wots_w253, wots_w254, wots_w255⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words3
