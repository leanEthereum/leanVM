module

public import Elf.Arm.Encoding

/-!
# One word of each form of `Encodes` that the linked file uses

Written by `run/enc_objdump_arm.py`. For each constructor of `NativeRustcArm.Encoding.Encodes` that
an instruction word of the nine functions of the linked file has, one such word, with its address
and the disassembly `llvm-objdump` gives it, and a theorem that the word encodes an instruction by
that constructor. The Lean kernel checks the constructor's hypotheses on the word (`decide`); the
decoder `decodeArmWord` is not used, and this file does not import it. Each theorem depends on
`propext` only.
-/

public section

namespace SphincsAsm.Witness.EncArmForms

open NativeRustcArm.Encoding

/-- A hypothesis of a constructor of `Encodes` on a literal word: decided by evaluation, with the
value of a logical immediate read off the fourth part of `LogicalImm`. -/
local macro "enc_check" : tactic =>
  `(tactic| first | decide | exact ⟨by decide, by decide, by decide, rfl⟩)

/-- `adrp x10, 0x200000`, at 0x210fc0. -/
theorem adrp_word : ∃ i, Encodes 0x210fc0 0x90ffff8a i :=
  ⟨_, by apply Encodes.adrp <;> enc_check⟩

/-- `add x29, sp, #0x0`, at 0x21075c. -/
theorem add_imm_word : ∃ i, Encodes 0x21075c 0x910003fd i :=
  ⟨_, by apply Encodes.add_imm .S0 <;> enc_check⟩

/-- `adds x28, x28, #0xc6`, at 0x21092c. -/
theorem adds_imm_word : ∃ i, Encodes 0x21092c 0xb1031b9c i :=
  ⟨_, by apply Encodes.adds_imm .S0 <;> enc_check⟩

/-- `sub x9, sp, #0x6, lsl #12`, at 0x210760. -/
theorem sub_imm_word : ∃ i, Encodes 0x210760 0xd1401be9 i :=
  ⟨_, by apply Encodes.sub_imm .S12 <;> enc_check⟩

/-- `subs xzr, x8, #0x510`, at 0x21097c. -/
theorem subs_imm_word : ∃ i, Encodes 0x21097c 0xf114411f i :=
  ⟨_, by apply Encodes.subs_imm .S0 <;> enc_check⟩

/-- `and x18, x8, #0x6`, at 0x2110c8. -/
theorem and_imm_word : ∃ i, Encodes 0x2110c8 0x927f0512 i :=
  ⟨_, by apply Encodes.and_imm _ <;> enc_check⟩

/-- `mov x9, #0x101010101010101`, at 0x210724. -/
theorem orr_imm_word : ∃ i, Encodes 0x210724 0xb200c3e9 i :=
  ⟨_, by apply Encodes.orr_imm _ <;> enc_check⟩

/-- `eor x11, x18, #0x7`, at 0x2110d0. -/
theorem eor_imm_word : ∃ i, Encodes 0x2110d0 0xd2400a4b i :=
  ⟨_, by apply Encodes.eor_imm _ <;> enc_check⟩

/-- `ands xzr, x8, #0x7`, at 0x2106b4. -/
theorem ands_imm_word : ∃ i, Encodes 0x2106b4 0xf240091f i :=
  ⟨_, by apply Encodes.ands_imm _ <;> enc_check⟩

/-- `mov x28, #-0x15a8`, at 0x2107e0. -/
theorem movn_word : ∃ i, Encodes 0x2107e0 0x9282b4fc i :=
  ⟨_, by apply Encodes.movn .LSL0 <;> enc_check⟩

/-- `mov w10, #0x15ba`, at 0x2107d4. -/
theorem movz_word : ∃ i, Encodes 0x2107d4 0x5282b74a i :=
  ⟨_, by apply Encodes.movz .LSL0 <;> enc_check⟩

/-- `bfi w18, w13, #1, #1`, at 0x211114. -/
theorem bfm_word : ∃ i, Encodes 0x211114 0x331f01b2 i :=
  ⟨_, by apply Encodes.bfm <;> enc_check⟩

/-- `lsr x13, x8, #3`, at 0x2110c0. -/
theorem ubfm_word : ∃ i, Encodes 0x2110c0 0xd343fd0d i :=
  ⟨_, by apply Encodes.ubfm <;> enc_check⟩

/-- `extr x4, x8, x8, #0x14`, at 0x213058. -/
theorem extr_word : ∃ i, Encodes 0x213058 0x93c85104 i :=
  ⟨_, by apply Encodes.extr <;> enc_check⟩

/-- `b 0x21153c <sphincs_verify+0xdf8>`, at 0x21152c. -/
theorem b_word : ∃ i, Encodes 0x21152c 0x14000004 i :=
  ⟨_, by apply Encodes.b <;> enc_check⟩

/-- `bl 0x2106ac <memcpy>`, at 0x2108e4. -/
theorem bl_word : ∃ i, Encodes 0x2108e4 0x97ffff72 i :=
  ⟨_, by apply Encodes.bl <;> enc_check⟩

/-- `b.ne 0x210764 <sphincs_verify+0x20>`, at 0x210770. -/
theorem b_cond_word : ∃ i, Encodes 0x210770 0x54ffffa1 i :=
  ⟨_, by apply Encodes.b_cond .NE <;> enc_check⟩

/-- `cbz x26, 0x2116a8 <sphincs_verify+0xf64>`, at 0x211538. -/
theorem cbz_word : ∃ i, Encodes 0x211538 0xb4000b9a i :=
  ⟨_, by apply Encodes.cbz <;> enc_check⟩

/-- `ret x30`, at 0x211e78. -/
theorem ret_word : ∃ i, Encodes 0x211e78 0xd65f03c0 i :=
  ⟨_, by apply Encodes.ret <;> enc_check⟩

/-- `stp x29, x30, [sp, #-0x60]!`, at 0x210744. -/
theorem stp64_word : ∃ i, Encodes 0x210744 0xa9ba7bfd i :=
  ⟨_, by apply Encodes.stp64 (some .Pre) <;> enc_check⟩

/-- `ldp x8, x9, [x0]`, at 0x21077c. -/
theorem ldp64_word : ∃ i, Encodes 0x21077c 0xa9402408 i :=
  ⟨_, by apply Encodes.ldp64 none <;> enc_check⟩

/-- `strb wzr, [x21]`, at 0x211284. -/
theorem strb_uimm_word : ∃ i, Encodes 0x211284 0x390002bf i :=
  ⟨_, by apply Encodes.strb_uimm <;> enc_check⟩

/-- `ldrb w8, [x21, #0x24]`, at 0x2111d8. -/
theorem ldrb_uimm_word : ∃ i, Encodes 0x2111d8 0x394092a8 i :=
  ⟨_, by apply Encodes.ldrb_uimm <;> enc_check⟩

/-- `strh w8, [sp, #0x5a]`, at 0x2107c8. -/
theorem strh_uimm_word : ∃ i, Encodes 0x2107c8 0x7900b7e8 i :=
  ⟨_, by apply Encodes.strh_uimm <;> enc_check⟩

/-- `ldrh w10, [x0, #0x10]`, at 0x210780. -/
theorem ldrh_uimm_word : ∃ i, Encodes 0x210780 0x7940200a i :=
  ⟨_, by apply Encodes.ldrh_uimm <;> enc_check⟩

/-- `str w9, [sp, #0x28]`, at 0x21095c. -/
theorem str32_uimm_word : ∃ i, Encodes 0x21095c 0xb9002be9 i :=
  ⟨_, by apply Encodes.str32_uimm <;> enc_check⟩

/-- `ldr w9, [x27]`, at 0x210950. -/
theorem ldr32_uimm_word : ∃ i, Encodes 0x210950 0xb9400369 i :=
  ⟨_, by apply Encodes.ldr32_uimm <;> enc_check⟩

/-- `str x9, [sp, #0x40]`, at 0x2107a4. -/
theorem str64_uimm_word : ∃ i, Encodes 0x2107a4 0xf90023e9 i :=
  ⟨_, by apply Encodes.str64_uimm <;> enc_check⟩

/-- `ldr xzr, [sp]`, at 0x210768. -/
theorem ldr64_uimm_word : ∃ i, Encodes 0x210768 0xf94003ff i :=
  ⟨_, by apply Encodes.ldr64_uimm <;> enc_check⟩

/-- `sturb w9, [x29, #-0x1]`, at 0x2135e0. -/
theorem sturb_word : ∃ i, Encodes 0x2135e0 0x381ff3a9 i :=
  ⟨_, by apply Encodes.sturb <;> enc_check⟩

/-- `ldurb w9, [x29, #-0x1]`, at 0x2135c8. -/
theorem ldurb_word : ∃ i, Encodes 0x2135c8 0x385ff3a9 i :=
  ⟨_, by apply Encodes.ldurb <;> enc_check⟩

/-- `sturh w8, [x22, #0x22]`, at 0x210830. -/
theorem sturh_word : ∃ i, Encodes 0x210830 0x780222c8 i :=
  ⟨_, by apply Encodes.sturh <;> enc_check⟩

/-- `ldurh w10, [x25, #-0x38]`, at 0x210800. -/
theorem ldurh_word : ∃ i, Encodes 0x210800 0x785c832a i :=
  ⟨_, by apply Encodes.ldurh <;> enc_check⟩

/-- `stur w10, [x21, #0x23]`, at 0x2110b4. -/
theorem stur32_word : ∃ i, Encodes 0x2110b4 0xb80232aa i :=
  ⟨_, by apply Encodes.stur32 <;> enc_check⟩

/-- `ldur w10, [x11, #0x3]`, at 0x2110a4. -/
theorem ldur32_word : ∃ i, Encodes 0x2110a4 0xb840316a i :=
  ⟨_, by apply Encodes.ldur32 <;> enc_check⟩

/-- `stur x8, [sp, #0x4a]`, at 0x2107b0. -/
theorem stur64_word : ∃ i, Encodes 0x2107b0 0xf804a3e8 i :=
  ⟨_, by apply Encodes.stur64 <;> enc_check⟩

/-- `ldur x8, [x0, #0x12]`, at 0x21079c. -/
theorem ldur64_word : ∃ i, Encodes 0x21079c 0xf8412008 i :=
  ⟨_, by apply Encodes.ldur64 <;> enc_check⟩

/-- `strb w9, [x8], #0x1`, at 0x2106cc. -/
theorem strb_post_word : ∃ i, Encodes 0x2106cc 0x38001509 i :=
  ⟨_, by apply Encodes.strb_post <;> enc_check⟩

/-- `ldrb w9, [x1], #0x1`, at 0x2106c4. -/
theorem ldrb_post_word : ∃ i, Encodes 0x2106c4 0x38401429 i :=
  ⟨_, by apply Encodes.ldrb_post <;> enc_check⟩

/-- `str x11, [x9], #0x8`, at 0x2111d0. -/
theorem str64_post_word : ∃ i, Encodes 0x2111d0 0xf800852b i :=
  ⟨_, by apply Encodes.str64_post <;> enc_check⟩

/-- `strb w8, [x9, x23]`, at 0x2118c4. -/
theorem strb_reg_word : ∃ i, Encodes 0x2118c4 0x38376928 i :=
  ⟨_, by apply Encodes.strb_reg .UXTX .E0 <;> enc_check⟩

/-- `ldrb w13, [x20, x13]`, at 0x2110d8. -/
theorem ldrb_reg_word : ∃ i, Encodes 0x2110d8 0x386d6a8d i :=
  ⟨_, by apply Encodes.ldrb_reg .UXTX .E0 <;> enc_check⟩

/-- `str x9, [x0, x8]`, at 0x2106e4. -/
theorem str64_reg_word : ∃ i, Encodes 0x2106e4 0xf8286809 i :=
  ⟨_, by apply Encodes.str64_reg .UXTX .E0 <;> enc_check⟩

/-- `ldr x19, [x24, x28, lsl #3]`, at 0x211268. -/
theorem ldr64_reg_word : ∃ i, Encodes 0x211268 0xf87c7b13 i :=
  ⟨_, by apply Encodes.ldr64_reg .UXTX .E3 <;> enc_check⟩

/-- `bic w16, w10, w0`, at 0x211104. -/
theorem bic_s_word : ∃ i, Encodes 0x211104 0x0a200150 i :=
  ⟨_, by apply Encodes.bic_s .LSL <;> enc_check⟩

/-- `orr x20, xzr, x2`, at 0x210794. -/
theorem orr_s_word : ∃ i, Encodes 0x210794 0xaa0203f4 i :=
  ⟨_, by apply Encodes.orr_s .LSL <;> enc_check⟩

/-- `orn w16, wzr, w16`, at 0x211194. -/
theorem orn_s_word : ∃ i, Encodes 0x211194 0x2a3003f0 i :=
  ⟨_, by apply Encodes.orn_s .LSL <;> enc_check⟩

/-- `eor x9, x14, x9`, at 0x211414. -/
theorem eor_s_word : ∃ i, Encodes 0x211414 0xca0901c9 i :=
  ⟨_, by apply Encodes.eor_s .LSL <;> enc_check⟩

/-- `ands xzr, x11, x19`, at 0x211334. -/
theorem ands_s_word : ∃ i, Encodes 0x211334 0xea13017f i :=
  ⟨_, by apply Encodes.ands_s .LSL <;> enc_check⟩

/-- `add x27, x2, x10`, at 0x2107dc. -/
theorem add_s_word : ∃ i, Encodes 0x2107dc 0x8b0a005b i :=
  ⟨_, by apply Encodes.add_s .LSL <;> enc_check⟩

/-- `sub w8, w8, w24`, at 0x211398. -/
theorem sub_s_word : ∃ i, Encodes 0x211398 0x4b180108 i :=
  ⟨_, by apply Encodes.sub_s .LSL <;> enc_check⟩

/-- `subs xzr, x26, x8`, at 0x211540. -/
theorem subs_s_word : ∃ i, Encodes 0x211540 0xeb08035f i :=
  ⟨_, by apply Encodes.subs_s .LSL <;> enc_check⟩

/-- `subs xzr, sp, x9`, at 0x21076c. -/
theorem subs_ext_word : ∃ i, Encodes 0x21076c 0xeb2963ff i :=
  ⟨_, by apply Encodes.subs_ext .UXTX .E0 <;> enc_check⟩

/-- `csel x9, x12, x8, eq`, at 0x211350. -/
theorem csel_word : ∃ i, Encodes 0x211350 0x9a880189 i :=
  ⟨_, by apply Encodes.csel .EQ <;> enc_check⟩

/-- `lsl x11, x11, x24`, at 0x21131c. -/
theorem lslv_word : ∃ i, Encodes 0x21131c 0x9ad8216b i :=
  ⟨_, by apply Encodes.lslv <;> enc_check⟩

/-- `lsr w18, w13, w18`, at 0x2110f0. -/
theorem lsrv_word : ∃ i, Encodes 0x2110f0 0x1ad225b2 i :=
  ⟨_, by apply Encodes.lsrv <;> enc_check⟩

/-- `rev w22, w8`, at 0x210e58. -/
theorem rev_w_word : ∃ i, Encodes 0x210e58 0x5ac00916 i :=
  ⟨_, by apply Encodes.rev_w <;> enc_check⟩

/-- `rev x8, x8`, at 0x211258. -/
theorem rev_x_word : ∃ i, Encodes 0x211258 0xdac00d08 i :=
  ⟨_, by apply Encodes.rev_x <;> enc_check⟩

/-- `madd x22, x28, x9, x10`, at 0x211288. -/
theorem madd_word : ∃ i, Encodes 0x211288 0x9b092b96 i :=
  ⟨_, by apply Encodes.madd <;> enc_check⟩

end SphincsAsm.Witness.EncArmForms

end

/-- info: 'SphincsAsm.Witness.EncArmForms.adrp_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.adrp_word

/-- info: 'SphincsAsm.Witness.EncArmForms.add_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.add_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.adds_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.adds_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.sub_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.sub_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.subs_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.subs_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.and_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.and_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.orr_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.orr_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.eor_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.eor_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ands_imm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ands_imm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.movn_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.movn_word

/-- info: 'SphincsAsm.Witness.EncArmForms.movz_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.movz_word

/-- info: 'SphincsAsm.Witness.EncArmForms.bfm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.bfm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ubfm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ubfm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.extr_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.extr_word

/-- info: 'SphincsAsm.Witness.EncArmForms.b_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.b_word

/-- info: 'SphincsAsm.Witness.EncArmForms.bl_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.bl_word

/-- info: 'SphincsAsm.Witness.EncArmForms.b_cond_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.b_cond_word

/-- info: 'SphincsAsm.Witness.EncArmForms.cbz_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.cbz_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ret_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ret_word

/-- info: 'SphincsAsm.Witness.EncArmForms.stp64_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.stp64_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldp64_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldp64_word

/-- info: 'SphincsAsm.Witness.EncArmForms.strb_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.strb_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldrb_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldrb_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.strh_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.strh_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldrh_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldrh_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.str32_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.str32_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldr32_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldr32_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.str64_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.str64_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldr64_uimm_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldr64_uimm_word

/-- info: 'SphincsAsm.Witness.EncArmForms.sturb_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.sturb_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldurb_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldurb_word

/-- info: 'SphincsAsm.Witness.EncArmForms.sturh_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.sturh_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldurh_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldurh_word

/-- info: 'SphincsAsm.Witness.EncArmForms.stur32_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.stur32_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldur32_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldur32_word

/-- info: 'SphincsAsm.Witness.EncArmForms.stur64_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.stur64_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldur64_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldur64_word

/-- info: 'SphincsAsm.Witness.EncArmForms.strb_post_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.strb_post_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldrb_post_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldrb_post_word

/-- info: 'SphincsAsm.Witness.EncArmForms.str64_post_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.str64_post_word

/-- info: 'SphincsAsm.Witness.EncArmForms.strb_reg_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.strb_reg_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldrb_reg_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldrb_reg_word

/-- info: 'SphincsAsm.Witness.EncArmForms.str64_reg_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.str64_reg_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ldr64_reg_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ldr64_reg_word

/-- info: 'SphincsAsm.Witness.EncArmForms.bic_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.bic_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.orr_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.orr_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.orn_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.orn_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.eor_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.eor_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.ands_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.ands_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.add_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.add_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.sub_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.sub_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.subs_s_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.subs_s_word

/-- info: 'SphincsAsm.Witness.EncArmForms.subs_ext_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.subs_ext_word

/-- info: 'SphincsAsm.Witness.EncArmForms.csel_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.csel_word

/-- info: 'SphincsAsm.Witness.EncArmForms.lslv_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.lslv_word

/-- info: 'SphincsAsm.Witness.EncArmForms.lsrv_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.lsrv_word

/-- info: 'SphincsAsm.Witness.EncArmForms.rev_w_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.rev_w_word

/-- info: 'SphincsAsm.Witness.EncArmForms.rev_x_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.rev_x_word

/-- info: 'SphincsAsm.Witness.EncArmForms.madd_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmForms.madd_word
