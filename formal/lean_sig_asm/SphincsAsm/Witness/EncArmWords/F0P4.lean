module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 256 to 319 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w256 : WordOk verifyBytes Sphincs.SphincsVerify.code 256 0x210b44 0x9103f11c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w257 : WordOk verifyBytes Sphincs.SphincsVerify.code 257 0x210b48 0x91043913 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w258 : WordOk verifyBytes Sphincs.SphincsVerify.code 258 0x210b4c 0x910173f9 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w259 : WordOk verifyBytes Sphincs.SphincsVerify.code 259 0x210b50 0x97fffed7 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w260 : WordOk verifyBytes Sphincs.SphincsVerify.code 260 0x210b54 0x52840e48 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w261 : WordOk verifyBytes Sphincs.SphincsVerify.code 261 0x210b58 0x5284108a := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w262 : WordOk verifyBytes Sphincs.SphincsVerify.code 262 0x210b5c 0x91400bec := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w263 : WordOk verifyBytes Sphincs.SphincsVerify.code 263 0x210b60 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w264 : WordOk verifyBytes Sphincs.SphincsVerify.code 264 0x210b64 0x8b0a028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w265 : WordOk verifyBytes Sphincs.SphincsVerify.code 265 0x210b68 0x911d018c := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w266 : WordOk verifyBytes Sphincs.SphincsVerify.code 266 0x210b6c 0xa9402d09 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w267 : WordOk verifyBytes Sphincs.SphincsVerify.code 267 0x210b70 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w268 : WordOk verifyBytes Sphincs.SphincsVerify.code 268 0x210b74 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w269 : WordOk verifyBytes Sphincs.SphincsVerify.code 269 0x210b78 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w270 : WordOk verifyBytes Sphincs.SphincsVerify.code 270 0x210b7c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w271 : WordOk verifyBytes Sphincs.SphincsVerify.code 271 0x210b80 0x780a02c8 := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem verify_w272 : WordOk verifyBytes Sphincs.SphincsVerify.code 272 0x210b84 0x528412c8 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w273 : WordOk verifyBytes Sphincs.SphincsVerify.code 273 0x210b88 0x910c0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w274 : WordOk verifyBytes Sphincs.SphincsVerify.code 274 0x210b8c 0xa9092ec9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w275 : WordOk verifyBytes Sphincs.SphincsVerify.code 275 0x210b90 0xa9402d49 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w276 : WordOk verifyBytes Sphincs.SphincsVerify.code 276 0x210b94 0x7940214a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w277 : WordOk verifyBytes Sphincs.SphincsVerify.code 277 0x210b98 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w278 : WordOk verifyBytes Sphincs.SphincsVerify.code 278 0x210b9c 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w279 : WordOk verifyBytes Sphincs.SphincsVerify.code 279 0x210ba0 0xf80ba309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w280 : WordOk verifyBytes Sphincs.SphincsVerify.code 280 0x210ba4 0x7901970a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w281 : WordOk verifyBytes Sphincs.SphincsVerify.code 281 0x210ba8 0xa9402909 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w282 : WordOk verifyBytes Sphincs.SphincsVerify.code 282 0x210bac 0xf80c230b := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w283 : WordOk verifyBytes Sphincs.SphincsVerify.code 283 0x210bb0 0x5284150b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w284 : WordOk verifyBytes Sphincs.SphincsVerify.code 284 0x210bb4 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w285 : WordOk verifyBytes Sphincs.SphincsVerify.code 285 0x210bb8 0xf80cc309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w286 : WordOk verifyBytes Sphincs.SphincsVerify.code 286 0x210bbc 0x8b0b0289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w287 : WordOk verifyBytes Sphincs.SphincsVerify.code 287 0x210bc0 0x5284198b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w288 : WordOk verifyBytes Sphincs.SphincsVerify.code 288 0x210bc4 0xf80d430a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w289 : WordOk verifyBytes Sphincs.SphincsVerify.code 289 0x210bc8 0x79402129 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w290 : WordOk verifyBytes Sphincs.SphincsVerify.code 290 0x210bcc 0x5284174a := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w291 : WordOk verifyBytes Sphincs.SphincsVerify.code 291 0x210bd0 0x7901bb08 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w292 : WordOk verifyBytes Sphincs.SphincsVerify.code 292 0x210bd4 0xf9505a88 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w293 : WordOk verifyBytes Sphincs.SphincsVerify.code 293 0x210bd8 0x8b0a028a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w294 : WordOk verifyBytes Sphincs.SphincsVerify.code 294 0x210bdc 0x7901df09 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w295 : WordOk verifyBytes Sphincs.SphincsVerify.code 295 0x210be0 0xf9505689 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w296 : WordOk verifyBytes Sphincs.SphincsVerify.code 296 0x210be4 0x8b0b028b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w297 : WordOk verifyBytes Sphincs.SphincsVerify.code 297 0x210be8 0xf80e6308 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w298 : WordOk verifyBytes Sphincs.SphincsVerify.code 298 0x210bec 0x79402148 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w299 : WordOk verifyBytes Sphincs.SphincsVerify.code 299 0x210bf0 0xf80de309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w300 : WordOk verifyBytes Sphincs.SphincsVerify.code 300 0x210bf4 0x79020308 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w301 : WordOk verifyBytes Sphincs.SphincsVerify.code 301 0x210bf8 0xa9402548 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w302 : WordOk verifyBytes Sphincs.SphincsVerify.code 302 0x210bfc 0x52841bca := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w303 : WordOk verifyBytes Sphincs.SphincsVerify.code 303 0x210c00 0xf91413e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w304 : WordOk verifyBytes Sphincs.SphincsVerify.code 304 0x210c04 0xf9140fe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w305 : WordOk verifyBytes Sphincs.SphincsVerify.code 305 0x210c08 0xa9402169 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w306 : WordOk verifyBytes Sphincs.SphincsVerify.code 306 0x210c0c 0xf80ea189 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w307 : WordOk verifyBytes Sphincs.SphincsVerify.code 307 0x210c10 0x8b0a0289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w308 : WordOk verifyBytes Sphincs.SphincsVerify.code 308 0x210c14 0x7940216a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w309 : WordOk verifyBytes Sphincs.SphincsVerify.code 309 0x210c18 0xf80f2188 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w310 : WordOk verifyBytes Sphincs.SphincsVerify.code 310 0x210c1c 0x7901f58a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w311 : WordOk verifyBytes Sphincs.SphincsVerify.code 311 0x210c20 0x7940212a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w312 : WordOk verifyBytes Sphincs.SphincsVerify.code 312 0x210c24 0xa9402129 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w313 : WordOk verifyBytes Sphincs.SphincsVerify.code 313 0x210c28 0x7902198a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w314 : WordOk verifyBytes Sphincs.SphincsVerify.code 314 0x210c2c 0xf9507e8a := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w315 : WordOk verifyBytes Sphincs.SphincsVerify.code 315 0x210c30 0xf9000788 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w316 : WordOk verifyBytes Sphincs.SphincsVerify.code 316 0x210c34 0x52841e08 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w317 : WordOk verifyBytes Sphincs.SphincsVerify.code 317 0x210c38 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w318 : WordOk verifyBytes Sphincs.SphincsVerify.code 318 0x210c3c 0xf80fc189 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w319 : WordOk verifyBytes Sphincs.SphincsVerify.code 319 0x210c40 0xf9507a89 := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 256 to 319. -/
theorem verify_words4 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 256 0x210b44 0x9103f11c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 257 0x210b48 0x91043913 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 258 0x210b4c 0x910173f9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 259 0x210b50 0x97fffed7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 260 0x210b54 0x52840e48 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 261 0x210b58 0x5284108a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 262 0x210b5c 0x91400bec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 263 0x210b60 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 264 0x210b64 0x8b0a028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 265 0x210b68 0x911d018c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 266 0x210b6c 0xa9402d09 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 267 0x210b70 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 268 0x210b74 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 269 0x210b78 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 270 0x210b7c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 271 0x210b80 0x780a02c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 272 0x210b84 0x528412c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 273 0x210b88 0x910c0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 274 0x210b8c 0xa9092ec9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 275 0x210b90 0xa9402d49 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 276 0x210b94 0x7940214a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 277 0x210b98 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 278 0x210b9c 0x91348021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 279 0x210ba0 0xf80ba309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 280 0x210ba4 0x7901970a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 281 0x210ba8 0xa9402909 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 282 0x210bac 0xf80c230b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 283 0x210bb0 0x5284150b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 284 0x210bb4 0x79402108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 285 0x210bb8 0xf80cc309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 286 0x210bbc 0x8b0b0289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 287 0x210bc0 0x5284198b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 288 0x210bc4 0xf80d430a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 289 0x210bc8 0x79402129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 290 0x210bcc 0x5284174a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 291 0x210bd0 0x7901bb08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 292 0x210bd4 0xf9505a88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 293 0x210bd8 0x8b0a028a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 294 0x210bdc 0x7901df09 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 295 0x210be0 0xf9505689 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 296 0x210be4 0x8b0b028b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 297 0x210be8 0xf80e6308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 298 0x210bec 0x79402148 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 299 0x210bf0 0xf80de309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 300 0x210bf4 0x79020308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 301 0x210bf8 0xa9402548 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 302 0x210bfc 0x52841bca ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 303 0x210c00 0xf91413e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 304 0x210c04 0xf9140fe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 305 0x210c08 0xa9402169 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 306 0x210c0c 0xf80ea189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 307 0x210c10 0x8b0a0289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 308 0x210c14 0x7940216a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 309 0x210c18 0xf80f2188 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 310 0x210c1c 0x7901f58a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 311 0x210c20 0x7940212a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 312 0x210c24 0xa9402129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 313 0x210c28 0x7902198a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 314 0x210c2c 0xf9507e8a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 315 0x210c30 0xf9000788 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 316 0x210c34 0x52841e08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 317 0x210c38 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 318 0x210c3c 0xf80fc189 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 319 0x210c40 0xf9507a89 :=
  ⟨verify_w256, verify_w257, verify_w258, verify_w259, verify_w260, verify_w261, verify_w262,
    verify_w263, verify_w264, verify_w265, verify_w266, verify_w267, verify_w268, verify_w269,
    verify_w270, verify_w271, verify_w272, verify_w273, verify_w274, verify_w275, verify_w276,
    verify_w277, verify_w278, verify_w279, verify_w280, verify_w281, verify_w282, verify_w283,
    verify_w284, verify_w285, verify_w286, verify_w287, verify_w288, verify_w289, verify_w290,
    verify_w291, verify_w292, verify_w293, verify_w294, verify_w295, verify_w296, verify_w297,
    verify_w298, verify_w299, verify_w300, verify_w301, verify_w302, verify_w303, verify_w304,
    verify_w305, verify_w306, verify_w307, verify_w308, verify_w309, verify_w310, verify_w311,
    verify_w312, verify_w313, verify_w314, verify_w315, verify_w316, verify_w317, verify_w318,
    verify_w319⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words4
