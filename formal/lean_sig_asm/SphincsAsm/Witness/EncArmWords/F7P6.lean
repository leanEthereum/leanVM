module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 384 to 447 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w384 : WordOk wotsBytes Sphincs.WotsLeaf.code 384 0x213cd8 0xaa0703f3 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w385 : WordOk wotsBytes Sphincs.WotsLeaf.code 385 0x213cdc 0xf1000b9f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w386 : WordOk wotsBytes Sphincs.WotsLeaf.code 386 0x213ce0 0xa9402909 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w387 : WordOk wotsBytes Sphincs.WotsLeaf.code 387 0x213ce4 0x79402108 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w388 : WordOk wotsBytes Sphincs.WotsLeaf.code 388 0x213ce8 0x791893e8 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w389 : WordOk wotsBytes Sphincs.WotsLeaf.code 389 0x213cec 0xf9061fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w390 : WordOk wotsBytes Sphincs.WotsLeaf.code 390 0x213cf0 0xf90623ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w391 : WordOk wotsBytes Sphincs.WotsLeaf.code 391 0x213cf4 0x54fffd08 := by
  word_ok (apply Encodes.b_cond .HI)

set_option maxRecDepth 100000 in
theorem wots_w392 : WordOk wotsBytes Sphincs.WotsLeaf.code 392 0x213cf8 0x5ac00a68 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem wots_w393 : WordOk wotsBytes Sphincs.WotsLeaf.code 393 0x213cfc 0xb901abe8 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w394 : WordOk wotsBytes Sphincs.WotsLeaf.code 394 0x213d00 0xf9461fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w395 : WordOk wotsBytes Sphincs.WotsLeaf.code 395 0x213d04 0xf94623e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w396 : WordOk wotsBytes Sphincs.WotsLeaf.code 396 0x213d08 0x9107e3e0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w397 : WordOk wotsBytes Sphincs.WotsLeaf.code 397 0x213d0c 0x795893ea := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w398 : WordOk wotsBytes Sphincs.WotsLeaf.code 398 0x213d10 0x2a1f03e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w399 : WordOk wotsBytes Sphincs.WotsLeaf.code 399 0x213d14 0x52802b02 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem wots_w400 : WordOk wotsBytes Sphincs.WotsLeaf.code 400 0x213d18 0xf9062be8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w401 : WordOk wotsBytes Sphincs.WotsLeaf.code 401 0x213d1c 0xb941a3e8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w402 : WordOk wotsBytes Sphincs.WotsLeaf.code 402 0x213d20 0xf9062fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w403 : WordOk wotsBytes Sphincs.WotsLeaf.code 403 0x213d24 0xb941abe9 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w404 : WordOk wotsBytes Sphincs.WotsLeaf.code 404 0x213d28 0x3931c3e8 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w405 : WordOk wotsBytes Sphincs.WotsLeaf.code 405 0x213d2c 0xf940cfe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w406 : WordOk wotsBytes Sphincs.WotsLeaf.code 406 0x213d30 0x7918c3ea := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w407 : WordOk wotsBytes Sphincs.WotsLeaf.code 407 0x213d34 0xf8001348 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w408 : WordOk wotsBytes Sphincs.WotsLeaf.code 408 0x213d38 0xb94193e8 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem wots_w409 : WordOk wotsBytes Sphincs.WotsLeaf.code 409 0x213d3c 0xf90637fc := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w410 : WordOk wotsBytes Sphincs.WotsLeaf.code 410 0x213d40 0xb800a348 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem wots_w411 : WordOk wotsBytes Sphincs.WotsLeaf.code 411 0x213d44 0x5ac00b88 := by
  word_ok (apply Encodes.rev_w)

set_option maxRecDepth 100000 in
theorem wots_w412 : WordOk wotsBytes Sphincs.WotsLeaf.code 412 0x213d48 0x3931e7ff := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w413 : WordOk wotsBytes Sphincs.WotsLeaf.code 413 0x213d4c 0xb800e349 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem wots_w414 : WordOk wotsBytes Sphincs.WotsLeaf.code 414 0x213d50 0xb8012348 := by
  word_ok (apply Encodes.stur32)

set_option maxRecDepth 100000 in
theorem wots_w415 : WordOk wotsBytes Sphincs.WotsLeaf.code 415 0x213d54 0x97fff269 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem wots_w416 : WordOk wotsBytes Sphincs.WotsLeaf.code 416 0x213d58 0xf941a7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w417 : WordOk wotsBytes Sphincs.WotsLeaf.code 417 0x213d5c 0xa9402688 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w418 : WordOk wotsBytes Sphincs.WotsLeaf.code 418 0x213d60 0x7940228b := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w419 : WordOk wotsBytes Sphincs.WotsLeaf.code 419 0x213d64 0x91004959 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w420 : WordOk wotsBytes Sphincs.WotsLeaf.code 420 0x213d68 0xf102233f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w421 : WordOk wotsBytes Sphincs.WotsLeaf.code 421 0x213d6c 0xa90026c8 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w422 : WordOk wotsBytes Sphincs.WotsLeaf.code 422 0x213d70 0x790022cb := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w423 : WordOk wotsBytes Sphincs.WotsLeaf.code 423 0x213d74 0xf901a7f9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w424 : WordOk wotsBytes Sphincs.WotsLeaf.code 424 0x213d78 0x540008e1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem wots_w425 : WordOk wotsBytes Sphincs.WotsLeaf.code 425 0x213d7c 0xa95fbfee := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w426 : WordOk wotsBytes Sphincs.WotsLeaf.code 426 0x213d80 0xf94163e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w427 : WordOk wotsBytes Sphincs.WotsLeaf.code 427 0x213d84 0xf94167ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w428 : WordOk wotsBytes Sphincs.WotsLeaf.code 428 0x213d88 0xf9416be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w429 : WordOk wotsBytes Sphincs.WotsLeaf.code 429 0x213d8c 0xf9416ff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w430 : WordOk wotsBytes Sphincs.WotsLeaf.code 430 0x213d90 0xf94173ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w431 : WordOk wotsBytes Sphincs.WotsLeaf.code 431 0x213d94 0xf94177ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w432 : WordOk wotsBytes Sphincs.WotsLeaf.code 432 0x213d98 0xf9417beb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w433 : WordOk wotsBytes Sphincs.WotsLeaf.code 433 0x213d9c 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w434 : WordOk wotsBytes Sphincs.WotsLeaf.code 434 0x213da0 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w435 : WordOk wotsBytes Sphincs.WotsLeaf.code 435 0x213da4 0xf9410bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w436 : WordOk wotsBytes Sphincs.WotsLeaf.code 436 0x213da8 0xa91fabe9 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem wots_w437 : WordOk wotsBytes Sphincs.WotsLeaf.code 437 0x213dac 0xf94107e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w438 : WordOk wotsBytes Sphincs.WotsLeaf.code 438 0x213db0 0xf9410fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w439 : WordOk wotsBytes Sphincs.WotsLeaf.code 439 0x213db4 0xf9417fef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w440 : WordOk wotsBytes Sphincs.WotsLeaf.code 440 0x213db8 0xf94183f2 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w441 : WordOk wotsBytes Sphincs.WotsLeaf.code 441 0x213dbc 0xf94123e0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w442 : WordOk wotsBytes Sphincs.WotsLeaf.code 442 0x213dc0 0xca080128 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w443 : WordOk wotsBytes Sphincs.WotsLeaf.code 443 0x213dc4 0xca1001c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w444 : WordOk wotsBytes Sphincs.WotsLeaf.code 444 0x213dc8 0xf94187ee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w445 : WordOk wotsBytes Sphincs.WotsLeaf.code 445 0x213dcc 0xf90107e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w446 : WordOk wotsBytes Sphincs.WotsLeaf.code 446 0x213dd0 0xf94113e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w447 : WordOk wotsBytes Sphincs.WotsLeaf.code 447 0x213dd4 0xf9418bf0 := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 384 to 447. -/
theorem wots_words6 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 384 0x213cd8 0xaa0703f3 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 385 0x213cdc 0xf1000b9f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 386 0x213ce0 0xa9402909 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 387 0x213ce4 0x79402108 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 388 0x213ce8 0x791893e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 389 0x213cec 0xf9061fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 390 0x213cf0 0xf90623ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 391 0x213cf4 0x54fffd08 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 392 0x213cf8 0x5ac00a68 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 393 0x213cfc 0xb901abe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 394 0x213d00 0xf9461fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 395 0x213d04 0xf94623e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 396 0x213d08 0x9107e3e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 397 0x213d0c 0x795893ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 398 0x213d10 0x2a1f03e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 399 0x213d14 0x52802b02 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 400 0x213d18 0xf9062be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 401 0x213d1c 0xb941a3e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 402 0x213d20 0xf9062fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 403 0x213d24 0xb941abe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 404 0x213d28 0x3931c3e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 405 0x213d2c 0xf940cfe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 406 0x213d30 0x7918c3ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 407 0x213d34 0xf8001348 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 408 0x213d38 0xb94193e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 409 0x213d3c 0xf90637fc ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 410 0x213d40 0xb800a348 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 411 0x213d44 0x5ac00b88 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 412 0x213d48 0x3931e7ff ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 413 0x213d4c 0xb800e349 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 414 0x213d50 0xb8012348 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 415 0x213d54 0x97fff269 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 416 0x213d58 0xf941a7ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 417 0x213d5c 0xa9402688 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 418 0x213d60 0x7940228b ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 419 0x213d64 0x91004959 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 420 0x213d68 0xf102233f ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 421 0x213d6c 0xa90026c8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 422 0x213d70 0x790022cb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 423 0x213d74 0xf901a7f9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 424 0x213d78 0x540008e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 425 0x213d7c 0xa95fbfee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 426 0x213d80 0xf94163e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 427 0x213d84 0xf94167ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 428 0x213d88 0xf9416be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 429 0x213d8c 0xf9416ff0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 430 0x213d90 0xf94173ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 431 0x213d94 0xf94177ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 432 0x213d98 0xf9417beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 433 0x213d9c 0xca0901c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 434 0x213da0 0xca0a01ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 435 0x213da4 0xf9410bee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 436 0x213da8 0xa91fabe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 437 0x213dac 0xf94107e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 438 0x213db0 0xf9410fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 439 0x213db4 0xf9417fef ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 440 0x213db8 0xf94183f2 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 441 0x213dbc 0xf94123e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 442 0x213dc0 0xca080128 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 443 0x213dc4 0xca1001c9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 444 0x213dc8 0xf94187ee ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 445 0x213dcc 0xf90107e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 446 0x213dd0 0xf94113e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 447 0x213dd4 0xf9418bf0 :=
  ⟨wots_w384, wots_w385, wots_w386, wots_w387, wots_w388, wots_w389, wots_w390, wots_w391,
    wots_w392, wots_w393, wots_w394, wots_w395, wots_w396, wots_w397, wots_w398, wots_w399,
    wots_w400, wots_w401, wots_w402, wots_w403, wots_w404, wots_w405, wots_w406, wots_w407,
    wots_w408, wots_w409, wots_w410, wots_w411, wots_w412, wots_w413, wots_w414, wots_w415,
    wots_w416, wots_w417, wots_w418, wots_w419, wots_w420, wots_w421, wots_w422, wots_w423,
    wots_w424, wots_w425, wots_w426, wots_w427, wots_w428, wots_w429, wots_w430, wots_w431,
    wots_w432, wots_w433, wots_w434, wots_w435, wots_w436, wots_w437, wots_w438, wots_w439,
    wots_w440, wots_w441, wots_w442, wots_w443, wots_w444, wots_w445, wots_w446, wots_w447⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words6
