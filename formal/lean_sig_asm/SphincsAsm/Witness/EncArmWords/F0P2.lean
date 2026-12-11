module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 128 to 191 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w128 : WordOk verifyBytes Sphincs.SphincsVerify.code 128 0x210944 0x911d02d6 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w129 : WordOk verifyBytes Sphincs.SphincsVerify.code 129 0x210948 0x910242c0 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w130 : WordOk verifyBytes Sphincs.SphincsVerify.code 130 0x21094c 0x97ffff6b := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w131 : WordOk verifyBytes Sphincs.SphincsVerify.code 131 0x210950 0xb9400369 := by
  word_ok (apply Encodes.ldr32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w132 : WordOk verifyBytes Sphincs.SphincsVerify.code 132 0x210954 0xaa1f03e8 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w133 : WordOk verifyBytes Sphincs.SphincsVerify.code 133 0x210958 0x910173ea := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w134 : WordOk verifyBytes Sphincs.SphincsVerify.code 134 0x21095c 0xb9002be9 := by
  word_ok (apply Encodes.str32_uimm)

set_option maxRecDepth 100000 in
theorem verify_w135 : WordOk verifyBytes Sphincs.SphincsVerify.code 135 0x210960 0x5282b7c9 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w136 : WordOk verifyBytes Sphincs.SphincsVerify.code 136 0x210964 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w137 : WordOk verifyBytes Sphincs.SphincsVerify.code 137 0x210968 0x8b08012b := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w138 : WordOk verifyBytes Sphincs.SphincsVerify.code 138 0x21096c 0x8b08014d := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w139 : WordOk verifyBytes Sphincs.SphincsVerify.code 139 0x210970 0x91004908 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w140 : WordOk verifyBytes Sphincs.SphincsVerify.code 140 0x210974 0xa940396c := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w141 : WordOk verifyBytes Sphincs.SphincsVerify.code 141 0x210978 0x7940216b := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w142 : WordOk verifyBytes Sphincs.SphincsVerify.code 142 0x21097c 0xf114411f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w143 : WordOk verifyBytes Sphincs.SphincsVerify.code 143 0x210980 0x790021ab := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w144 : WordOk verifyBytes Sphincs.SphincsVerify.code 144 0x210984 0xa90039ac := by
  word_ok (apply Encodes.stp64 none)

set_option maxRecDepth 100000 in
theorem verify_w145 : WordOk verifyBytes Sphincs.SphincsVerify.code 145 0x210988 0x54ffff01 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w146 : WordOk verifyBytes Sphincs.SphincsVerify.code 146 0x21098c 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w147 : WordOk verifyBytes Sphincs.SphincsVerify.code 147 0x210990 0x910173e1 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w148 : WordOk verifyBytes Sphincs.SphincsVerify.code 148 0x210994 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w149 : WordOk verifyBytes Sphincs.SphincsVerify.code 149 0x210998 0x91348000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w150 : WordOk verifyBytes Sphincs.SphincsVerify.code 150 0x21099c 0x910173f9 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w151 : WordOk verifyBytes Sphincs.SphincsVerify.code 151 0x2109a0 0x97ffff43 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w152 : WordOk verifyBytes Sphincs.SphincsVerify.code 152 0x2109a4 0x528359c8 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w153 : WordOk verifyBytes Sphincs.SphincsVerify.code 153 0x2109a8 0x7975be89 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w154 : WordOk verifyBytes Sphincs.SphincsVerify.code 154 0x2109ac 0xf94d728a := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w155 : WordOk verifyBytes Sphincs.SphincsVerify.code 155 0x2109b0 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w156 : WordOk verifyBytes Sphincs.SphincsVerify.code 156 0x2109b4 0x52835e4b := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w157 : WordOk verifyBytes Sphincs.SphincsVerify.code 157 0x2109b8 0x914017e0 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w158 : WordOk verifyBytes Sphincs.SphincsVerify.code 158 0x2109bc 0x79005309 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w159 : WordOk verifyBytes Sphincs.SphincsVerify.code 159 0x2109c0 0xa9402109 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w160 : WordOk verifyBytes Sphincs.SphincsVerify.code 160 0x2109c4 0xf802a30a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w161 : WordOk verifyBytes Sphincs.SphincsVerify.code 161 0x2109c8 0xf94d768a := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w162 : WordOk verifyBytes Sphincs.SphincsVerify.code 162 0x2109cc 0x914017e1 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w163 : WordOk verifyBytes Sphincs.SphincsVerify.code 163 0x2109d0 0x910c0000 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w164 : WordOk verifyBytes Sphincs.SphincsVerify.code 164 0x2109d4 0x91348021 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w165 : WordOk verifyBytes Sphincs.SphincsVerify.code 165 0x2109d8 0x5280a202 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w166 : WordOk verifyBytes Sphincs.SphincsVerify.code 166 0x2109dc 0xf913a7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w167 : WordOk verifyBytes Sphincs.SphincsVerify.code 167 0x2109e0 0x7975e288 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w168 : WordOk verifyBytes Sphincs.SphincsVerify.code 168 0x2109e4 0xf913a3e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w169 : WordOk verifyBytes Sphincs.SphincsVerify.code 169 0x2109e8 0x8b0b0289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w170 : WordOk verifyBytes Sphincs.SphincsVerify.code 170 0x2109ec 0xf803230a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w171 : WordOk verifyBytes Sphincs.SphincsVerify.code 171 0x2109f0 0x79007708 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w172 : WordOk verifyBytes Sphincs.SphincsVerify.code 172 0x2109f4 0xa940212a := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w173 : WordOk verifyBytes Sphincs.SphincsVerify.code 173 0x2109f8 0x52836089 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w174 : WordOk verifyBytes Sphincs.SphincsVerify.code 174 0x2109fc 0x8b090289 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w175 : WordOk verifyBytes Sphincs.SphincsVerify.code 175 0x210a00 0xf803c30a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w176 : WordOk verifyBytes Sphincs.SphincsVerify.code 176 0x210a04 0x7976068a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w177 : WordOk verifyBytes Sphincs.SphincsVerify.code 177 0x210a08 0xf8044308 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w178 : WordOk verifyBytes Sphincs.SphincsVerify.code 178 0x210a0c 0x79762a88 := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w179 : WordOk verifyBytes Sphincs.SphincsVerify.code 179 0x210a10 0x79009b0a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w180 : WordOk verifyBytes Sphincs.SphincsVerify.code 180 0x210a14 0xa9402929 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w181 : WordOk verifyBytes Sphincs.SphincsVerify.code 181 0x210a18 0x7900bf08 := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w182 : WordOk verifyBytes Sphincs.SphincsVerify.code 182 0x210a1c 0x528362c8 := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w183 : WordOk verifyBytes Sphincs.SphincsVerify.code 183 0x210a20 0x8b080288 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w184 : WordOk verifyBytes Sphincs.SphincsVerify.code 184 0x210a24 0xf805630a := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w185 : WordOk verifyBytes Sphincs.SphincsVerify.code 185 0x210a28 0x79764e8a := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w186 : WordOk verifyBytes Sphincs.SphincsVerify.code 186 0x210a2c 0xf804e309 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem verify_w187 : WordOk verifyBytes Sphincs.SphincsVerify.code 187 0x210a30 0xa9402508 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem verify_w188 : WordOk verifyBytes Sphincs.SphincsVerify.code 188 0x210a34 0x7900e30a := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem verify_w189 : WordOk verifyBytes Sphincs.SphincsVerify.code 189 0x210a38 0xf94d968a := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w190 : WordOk verifyBytes Sphincs.SphincsVerify.code 190 0x210a3c 0xf913c7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w191 : WordOk verifyBytes Sphincs.SphincsVerify.code 191 0x210a40 0xf94d9a88 := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 128 to 191. -/
theorem verify_words2 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 128 0x210944 0x911d02d6 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 129 0x210948 0x910242c0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 130 0x21094c 0x97ffff6b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 131 0x210950 0xb9400369 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 132 0x210954 0xaa1f03e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 133 0x210958 0x910173ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 134 0x21095c 0xb9002be9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 135 0x210960 0x5282b7c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 136 0x210964 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 137 0x210968 0x8b08012b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 138 0x21096c 0x8b08014d ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 139 0x210970 0x91004908 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 140 0x210974 0xa940396c ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 141 0x210978 0x7940216b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 142 0x21097c 0xf114411f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 143 0x210980 0x790021ab ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 144 0x210984 0xa90039ac ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 145 0x210988 0x54ffff01 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 146 0x21098c 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 147 0x210990 0x910173e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 148 0x210994 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 149 0x210998 0x91348000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 150 0x21099c 0x910173f9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 151 0x2109a0 0x97ffff43 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 152 0x2109a4 0x528359c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 153 0x2109a8 0x7975be89 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 154 0x2109ac 0xf94d728a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 155 0x2109b0 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 156 0x2109b4 0x52835e4b ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 157 0x2109b8 0x914017e0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 158 0x2109bc 0x79005309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 159 0x2109c0 0xa9402109 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 160 0x2109c4 0xf802a30a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 161 0x2109c8 0xf94d768a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 162 0x2109cc 0x914017e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 163 0x2109d0 0x910c0000 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 164 0x2109d4 0x91348021 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 165 0x2109d8 0x5280a202 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 166 0x2109dc 0xf913a7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 167 0x2109e0 0x7975e288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 168 0x2109e4 0xf913a3e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 169 0x2109e8 0x8b0b0289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 170 0x2109ec 0xf803230a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 171 0x2109f0 0x79007708 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 172 0x2109f4 0xa940212a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 173 0x2109f8 0x52836089 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 174 0x2109fc 0x8b090289 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 175 0x210a00 0xf803c30a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 176 0x210a04 0x7976068a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 177 0x210a08 0xf8044308 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 178 0x210a0c 0x79762a88 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 179 0x210a10 0x79009b0a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 180 0x210a14 0xa9402929 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 181 0x210a18 0x7900bf08 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 182 0x210a1c 0x528362c8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 183 0x210a20 0x8b080288 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 184 0x210a24 0xf805630a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 185 0x210a28 0x79764e8a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 186 0x210a2c 0xf804e309 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 187 0x210a30 0xa9402508 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 188 0x210a34 0x7900e30a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 189 0x210a38 0xf94d968a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 190 0x210a3c 0xf913c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 191 0x210a40 0xf94d9a88 :=
  ⟨verify_w128, verify_w129, verify_w130, verify_w131, verify_w132, verify_w133, verify_w134,
    verify_w135, verify_w136, verify_w137, verify_w138, verify_w139, verify_w140, verify_w141,
    verify_w142, verify_w143, verify_w144, verify_w145, verify_w146, verify_w147, verify_w148,
    verify_w149, verify_w150, verify_w151, verify_w152, verify_w153, verify_w154, verify_w155,
    verify_w156, verify_w157, verify_w158, verify_w159, verify_w160, verify_w161, verify_w162,
    verify_w163, verify_w164, verify_w165, verify_w166, verify_w167, verify_w168, verify_w169,
    verify_w170, verify_w171, verify_w172, verify_w173, verify_w174, verify_w175, verify_w176,
    verify_w177, verify_w178, verify_w179, verify_w180, verify_w181, verify_w182, verify_w183,
    verify_w184, verify_w185, verify_w186, verify_w187, verify_w188, verify_w189, verify_w190,
    verify_w191⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words2
