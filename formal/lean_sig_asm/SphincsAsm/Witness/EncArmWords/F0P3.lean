module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 192 to 255 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w192 : WordOk verifyBytes Sphincs.SphincsVerify.code 192 0x210a44 0xf913cbe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w193 : WordOk verifyBytes Sphincs.SphincsVerify.code 193 0x210a48 0x52836749 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w194 : WordOk verifyBytes Sphincs.SphincsVerify.code 194 0x210a4c 0xf807230a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w195 : WordOk verifyBytes Sphincs.SphincsVerify.code 195 0x210a50 0x7976728a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w196 : WordOk verifyBytes Sphincs.SphincsVerify.code 196 0x210a54 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w197 : WordOk verifyBytes Sphincs.SphincsVerify.code 197 0x210a58 0xf807a308 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w198 : WordOk verifyBytes Sphincs.SphincsVerify.code 198 0x210a5c 0x79769688 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w199 : WordOk verifyBytes Sphincs.SphincsVerify.code 199 0x210a60 0x7901070a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w200 : WordOk verifyBytes Sphincs.SphincsVerify.code 200 0x210a64 0xa9402929 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w201 : WordOk verifyBytes Sphincs.SphincsVerify.code 201 0x210a68 0x79012b08 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w202 : WordOk verifyBytes Sphincs.SphincsVerify.code 202 0x210a6c 0x52836988 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w203 : WordOk verifyBytes Sphincs.SphincsVerify.code 203 0x210a70 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w204 : WordOk verifyBytes Sphincs.SphincsVerify.code 204 0x210a74 0xf8084309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w205 : WordOk verifyBytes Sphincs.SphincsVerify.code 205 0x210a78 0xa9402508 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w206 : WordOk verifyBytes Sphincs.SphincsVerify.code 206 0x210a7c 0xf808c30a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w207 : WordOk verifyBytes Sphincs.SphincsVerify.code 207 0x210a80 0x7976ba8a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w208 : WordOk verifyBytes Sphincs.SphincsVerify.code 208 0x210a84 0x79014f0a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w209 : WordOk verifyBytes Sphincs.SphincsVerify.code 209 0x210a88 0xf809e309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w210 : WordOk verifyBytes Sphincs.SphincsVerify.code 210 0x210a8c 0xf8096308 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w211 : WordOk verifyBytes Sphincs.SphincsVerify.code 211 0x210a90 0x97ffff07 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w212 : WordOk verifyBytes Sphincs.SphincsVerify.code 212 0x210a94 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w213 : WordOk verifyBytes Sphincs.SphincsVerify.code 213 0x210a98 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w214 : WordOk verifyBytes Sphincs.SphincsVerify.code 214 0x210a9c 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w215 : WordOk verifyBytes Sphincs.SphincsVerify.code 215 0x210aa0 0x9137c000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w216 : WordOk verifyBytes Sphincs.SphincsVerify.code 216 0x210aa4 0x910c0021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w217 : WordOk verifyBytes Sphincs.SphincsVerify.code 217 0x210aa8 0x97ffff01 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w218 : WordOk verifyBytes Sphincs.SphincsVerify.code 218 0x210aac 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w219 : WordOk verifyBytes Sphincs.SphincsVerify.code 219 0x210ab0 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w220 : WordOk verifyBytes Sphincs.SphincsVerify.code 220 0x210ab4 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w221 : WordOk verifyBytes Sphincs.SphincsVerify.code 221 0x210ab8 0x91238000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w222 : WordOk verifyBytes Sphincs.SphincsVerify.code 222 0x210abc 0x9137c021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w223 : WordOk verifyBytes Sphincs.SphincsVerify.code 223 0x210ac0 0x97fffefb := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w224 : WordOk verifyBytes Sphincs.SphincsVerify.code 224 0x210ac4 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w225 : WordOk verifyBytes Sphincs.SphincsVerify.code 225 0x210ac8 0x914013e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w226 : WordOk verifyBytes Sphincs.SphincsVerify.code 226 0x210acc 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w227 : WordOk verifyBytes Sphincs.SphincsVerify.code 227 0x210ad0 0x91204000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w228 : WordOk verifyBytes Sphincs.SphincsVerify.code 228 0x210ad4 0x91238021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w229 : WordOk verifyBytes Sphincs.SphincsVerify.code 229 0x210ad8 0x97fffef5 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w230 : WordOk verifyBytes Sphincs.SphincsVerify.code 230 0x210adc 0x914013e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w231 : WordOk verifyBytes Sphincs.SphincsVerify.code 231 0x210ae0 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w232 : WordOk verifyBytes Sphincs.SphincsVerify.code 232 0x210ae4 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w233 : WordOk verifyBytes Sphincs.SphincsVerify.code 233 0x210ae8 0x910f4000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w234 : WordOk verifyBytes Sphincs.SphincsVerify.code 234 0x210aec 0x91204021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w235 : WordOk verifyBytes Sphincs.SphincsVerify.code 235 0x210af0 0x97fffeef := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w236 : WordOk verifyBytes Sphincs.SphincsVerify.code 236 0x210af4 0xb945a769 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w237 : WordOk verifyBytes Sphincs.SphincsVerify.code 237 0x210af8 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w238 : WordOk verifyBytes Sphincs.SphincsVerify.code 238 0x210afc 0xb90023e9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w239 : WordOk verifyBytes Sphincs.SphincsVerify.code 239 0x210b00 0x52836c49 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w240 : WordOk verifyBytes Sphincs.SphincsVerify.code 240 0x210b04 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w241 : WordOk verifyBytes Sphincs.SphincsVerify.code 241 0x210b08 0x8b08012a := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w242 : WordOk verifyBytes Sphincs.SphincsVerify.code 242 0x210b0c 0x8b08032c := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w243 : WordOk verifyBytes Sphincs.SphincsVerify.code 243 0x210b10 0x91004908 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w244 : WordOk verifyBytes Sphincs.SphincsVerify.code 244 0x210b14 0xa940354b := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w245 : WordOk verifyBytes Sphincs.SphincsVerify.code 245 0x210b18 0x7940214a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w246 : WordOk verifyBytes Sphincs.SphincsVerify.code 246 0x210b1c 0xf114411f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w247 : WordOk verifyBytes Sphincs.SphincsVerify.code 247 0x210b20 0x7900218a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w248 : WordOk verifyBytes Sphincs.SphincsVerify.code 248 0x210b24 0xa900358b := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w249 : WordOk verifyBytes Sphincs.SphincsVerify.code 249 0x210b28 0x54ffff01 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w250 : WordOk verifyBytes Sphincs.SphincsVerify.code 250 0x210b2c 0x91400be8 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w251 : WordOk verifyBytes Sphincs.SphincsVerify.code 251 0x210b30 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w252 : WordOk verifyBytes Sphincs.SphincsVerify.code 252 0x210b34 0x910173e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w253 : WordOk verifyBytes Sphincs.SphincsVerify.code 253 0x210b38 0x911d0108 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w254 : WordOk verifyBytes Sphincs.SphincsVerify.code 254 0x210b3c 0x91348000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w255 : WordOk verifyBytes Sphincs.SphincsVerify.code 255 0x210b40 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

/-- Words 192 to 255. -/
theorem verify_words3 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 192 0x210a44 0xf913cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 193 0x210a48 0x52836749 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 194 0x210a4c 0xf807230a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 195 0x210a50 0x7976728a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 196 0x210a54 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 197 0x210a58 0xf807a308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 198 0x210a5c 0x79769688 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 199 0x210a60 0x7901070a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 200 0x210a64 0xa9402929 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 201 0x210a68 0x79012b08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 202 0x210a6c 0x52836988 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 203 0x210a70 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 204 0x210a74 0xf8084309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 205 0x210a78 0xa9402508 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 206 0x210a7c 0xf808c30a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 207 0x210a80 0x7976ba8a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 208 0x210a84 0x79014f0a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 209 0x210a88 0xf809e309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 210 0x210a8c 0xf8096308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 211 0x210a90 0x97ffff07 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 212 0x210a94 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 213 0x210a98 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 214 0x210a9c 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 215 0x210aa0 0x9137c000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 216 0x210aa4 0x910c0021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 217 0x210aa8 0x97ffff01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 218 0x210aac 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 219 0x210ab0 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 220 0x210ab4 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 221 0x210ab8 0x91238000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 222 0x210abc 0x9137c021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 223 0x210ac0 0x97fffefb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 224 0x210ac4 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 225 0x210ac8 0x914013e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 226 0x210acc 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 227 0x210ad0 0x91204000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 228 0x210ad4 0x91238021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 229 0x210ad8 0x97fffef5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 230 0x210adc 0x914013e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 231 0x210ae0 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 232 0x210ae4 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 233 0x210ae8 0x910f4000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 234 0x210aec 0x91204021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 235 0x210af0 0x97fffeef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 236 0x210af4 0xb945a769 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 237 0x210af8 0xaa1f03e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 238 0x210afc 0xb90023e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 239 0x210b00 0x52836c49 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 240 0x210b04 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 241 0x210b08 0x8b08012a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 242 0x210b0c 0x8b08032c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 243 0x210b10 0x91004908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 244 0x210b14 0xa940354b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 245 0x210b18 0x7940214a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 246 0x210b1c 0xf114411f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 247 0x210b20 0x7900218a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 248 0x210b24 0xa900358b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 249 0x210b28 0x54ffff01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 250 0x210b2c 0x91400be8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 251 0x210b30 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 252 0x210b34 0x910173e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 253 0x210b38 0x911d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 254 0x210b3c 0x91348000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 255 0x210b40 0x5280a202 :=
  ⟨verify_w192, verify_w193, verify_w194, verify_w195, verify_w196, verify_w197, verify_w198,
    verify_w199, verify_w200, verify_w201, verify_w202, verify_w203, verify_w204, verify_w205,
    verify_w206, verify_w207, verify_w208, verify_w209, verify_w210, verify_w211, verify_w212,
    verify_w213, verify_w214, verify_w215, verify_w216, verify_w217, verify_w218, verify_w219,
    verify_w220, verify_w221, verify_w222, verify_w223, verify_w224, verify_w225, verify_w226,
    verify_w227, verify_w228, verify_w229, verify_w230, verify_w231, verify_w232, verify_w233,
    verify_w234, verify_w235, verify_w236, verify_w237, verify_w238, verify_w239, verify_w240,
    verify_w241, verify_w242, verify_w243, verify_w244, verify_w245, verify_w246, verify_w247,
    verify_w248, verify_w249, verify_w250, verify_w251, verify_w252, verify_w253, verify_w254,
    verify_w255⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words3
