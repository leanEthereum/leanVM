module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F3Bytes

/-!
# Words 192 to 227 of `Common.KeccakF.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem keccakF_w192 : WordOk keccakFBytes Common.KeccakF.code 192 0x213260 0x8a3e030f := by
  word_ok (apply Encodes.bic_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w193 : WordOk keccakFBytes Common.KeccakF.code 193 0x213264 0xca1c01f8 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w194 : WordOk keccakFBytes Common.KeccakF.code 194 0x213268 0xca17011c := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w195 : WordOk keccakFBytes Common.KeccakF.code 195 0x21326c 0xca15013e := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w196 : WordOk keccakFBytes Common.KeccakF.code 196 0x213270 0x910021d1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem keccakF_w197 : WordOk keccakFBytes Common.KeccakF.code 197 0x213274 0xca100148 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w198 : WordOk keccakFBytes Common.KeccakF.code 198 0x213278 0xca18016f := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w199 : WordOk keccakFBytes Common.KeccakF.code 199 0x21327c 0xf103023f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem keccakF_w200 : WordOk keccakFBytes Common.KeccakF.code 200 0x213280 0xca1b01a0 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem keccakF_w201 : WordOk keccakFBytes Common.KeccakF.code 201 0x213284 0x54ffecc1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem keccakF_w202 : WordOk keccakFBytes Common.KeccakF.code 202 0x213288 0xa9452fe9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w203 : WordOk keccakFBytes Common.KeccakF.code 203 0x21328c 0xf94007e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w204 : WordOk keccakFBytes Common.KeccakF.code 204 0x213290 0xf94033fe := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w205 : WordOk keccakFBytes Common.KeccakF.code 205 0x213294 0xa907cd12 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w206 : WordOk keccakFBytes Common.KeccakF.code 206 0x213298 0xf9000909 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w207 : WordOk keccakFBytes Common.KeccakF.code 207 0x21329c 0xa94327ea := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w208 : WordOk keccakFBytes Common.KeccakF.code 208 0x2132a0 0xa9002d0a := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w209 : WordOk keccakFBytes Common.KeccakF.code 209 0x2132a4 0xa901d909 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w210 : WordOk keccakFBytes Common.KeccakF.code 210 0x2132a8 0xa9442be9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w211 : WordOk keccakFBytes Common.KeccakF.code 211 0x2132ac 0xa908e503 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w212 : WordOk keccakFBytes Common.KeccakF.code 212 0x2132b0 0xa94867fa := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w213 : WordOk keccakFBytes Common.KeccakF.code 213 0x2132b4 0xa909dd14 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w214 : WordOk keccakFBytes Common.KeccakF.code 214 0x2132b8 0xa94b4ff4 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w215 : WordOk keccakFBytes Common.KeccakF.code 215 0x2132bc 0xa903b109 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w216 : WordOk keccakFBytes Common.KeccakF.code 216 0x2132c0 0xf94017e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem keccakF_w217 : WordOk keccakFBytes Common.KeccakF.code 217 0x2132c4 0xa90ac115 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w218 : WordOk keccakFBytes Common.KeccakF.code 218 0x2132c8 0xa94a57f6 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w219 : WordOk keccakFBytes Common.KeccakF.code 219 0x2132cc 0xa90bed18 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w220 : WordOk keccakFBytes Common.KeccakF.code 220 0x2132d0 0xa9495ff8 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w221 : WordOk keccakFBytes Common.KeccakF.code 221 0x2132d4 0xa902910a := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w222 : WordOk keccakFBytes Common.KeccakF.code 222 0x2132d8 0xa9476ffc := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w223 : WordOk keccakFBytes Common.KeccakF.code 223 0x2132dc 0xa904a506 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w224 : WordOk keccakFBytes Common.KeccakF.code 224 0x2132e0 0xa9058502 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w225 : WordOk keccakFBytes Common.KeccakF.code 225 0x2132e4 0xa9069507 := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem keccakF_w226 : WordOk keccakFBytes Common.KeccakF.code 226 0x2132e8 0x910303ff := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem keccakF_w227 : WordOk keccakFBytes Common.KeccakF.code 227 0x2132ec 0xd65f03c0 := by
  word_ok (apply Encodes.ret)

/-- Words 192 to 227. -/
theorem keccakF_words3 :
    WordOk keccakFBytes Common.KeccakF.code 192 0x213260 0x8a3e030f ∧
    WordOk keccakFBytes Common.KeccakF.code 193 0x213264 0xca1c01f8 ∧
    WordOk keccakFBytes Common.KeccakF.code 194 0x213268 0xca17011c ∧
    WordOk keccakFBytes Common.KeccakF.code 195 0x21326c 0xca15013e ∧
    WordOk keccakFBytes Common.KeccakF.code 196 0x213270 0x910021d1 ∧
    WordOk keccakFBytes Common.KeccakF.code 197 0x213274 0xca100148 ∧
    WordOk keccakFBytes Common.KeccakF.code 198 0x213278 0xca18016f ∧
    WordOk keccakFBytes Common.KeccakF.code 199 0x21327c 0xf103023f ∧
    WordOk keccakFBytes Common.KeccakF.code 200 0x213280 0xca1b01a0 ∧
    WordOk keccakFBytes Common.KeccakF.code 201 0x213284 0x54ffecc1 ∧
    WordOk keccakFBytes Common.KeccakF.code 202 0x213288 0xa9452fe9 ∧
    WordOk keccakFBytes Common.KeccakF.code 203 0x21328c 0xf94007e8 ∧
    WordOk keccakFBytes Common.KeccakF.code 204 0x213290 0xf94033fe ∧
    WordOk keccakFBytes Common.KeccakF.code 205 0x213294 0xa907cd12 ∧
    WordOk keccakFBytes Common.KeccakF.code 206 0x213298 0xf9000909 ∧
    WordOk keccakFBytes Common.KeccakF.code 207 0x21329c 0xa94327ea ∧
    WordOk keccakFBytes Common.KeccakF.code 208 0x2132a0 0xa9002d0a ∧
    WordOk keccakFBytes Common.KeccakF.code 209 0x2132a4 0xa901d909 ∧
    WordOk keccakFBytes Common.KeccakF.code 210 0x2132a8 0xa9442be9 ∧
    WordOk keccakFBytes Common.KeccakF.code 211 0x2132ac 0xa908e503 ∧
    WordOk keccakFBytes Common.KeccakF.code 212 0x2132b0 0xa94867fa ∧
    WordOk keccakFBytes Common.KeccakF.code 213 0x2132b4 0xa909dd14 ∧
    WordOk keccakFBytes Common.KeccakF.code 214 0x2132b8 0xa94b4ff4 ∧
    WordOk keccakFBytes Common.KeccakF.code 215 0x2132bc 0xa903b109 ∧
    WordOk keccakFBytes Common.KeccakF.code 216 0x2132c0 0xf94017e9 ∧
    WordOk keccakFBytes Common.KeccakF.code 217 0x2132c4 0xa90ac115 ∧
    WordOk keccakFBytes Common.KeccakF.code 218 0x2132c8 0xa94a57f6 ∧
    WordOk keccakFBytes Common.KeccakF.code 219 0x2132cc 0xa90bed18 ∧
    WordOk keccakFBytes Common.KeccakF.code 220 0x2132d0 0xa9495ff8 ∧
    WordOk keccakFBytes Common.KeccakF.code 221 0x2132d4 0xa902910a ∧
    WordOk keccakFBytes Common.KeccakF.code 222 0x2132d8 0xa9476ffc ∧
    WordOk keccakFBytes Common.KeccakF.code 223 0x2132dc 0xa904a506 ∧
    WordOk keccakFBytes Common.KeccakF.code 224 0x2132e0 0xa9058502 ∧
    WordOk keccakFBytes Common.KeccakF.code 225 0x2132e4 0xa9069507 ∧
    WordOk keccakFBytes Common.KeccakF.code 226 0x2132e8 0x910303ff ∧
    WordOk keccakFBytes Common.KeccakF.code 227 0x2132ec 0xd65f03c0 :=
  ⟨keccakF_w192, keccakF_w193, keccakF_w194, keccakF_w195, keccakF_w196, keccakF_w197, keccakF_w198,
    keccakF_w199, keccakF_w200, keccakF_w201, keccakF_w202, keccakF_w203, keccakF_w204,
    keccakF_w205, keccakF_w206, keccakF_w207, keccakF_w208, keccakF_w209, keccakF_w210,
    keccakF_w211, keccakF_w212, keccakF_w213, keccakF_w214, keccakF_w215, keccakF_w216,
    keccakF_w217, keccakF_w218, keccakF_w219, keccakF_w220, keccakF_w221, keccakF_w222,
    keccakF_w223, keccakF_w224, keccakF_w225, keccakF_w226, keccakF_w227⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.keccakF_words3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.keccakF_words3
