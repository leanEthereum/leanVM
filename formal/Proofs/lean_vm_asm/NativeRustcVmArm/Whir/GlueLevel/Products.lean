module

public import NativeRustcVmArm.Whir.GlueLevel.Head

set_option linter.concreteInstances false

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.GlueLevel
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Transcript (Agree)

@[expose] public section

abbrev lam (m : MachineData) := ewOf m.dmem m.regs.X1.toBitVec
abbrev ood (m : MachineData) := ewOf m.dmem m.regs.X2.toBitVec
abbrev bat (m : MachineData) := ewOf m.dmem m.regs.X3.toBitVec
abbrev claimRegs (m : MachineData) : EW := ⟨m.regs.X22, m.regs.X23, m.regs.X24⟩

end

public section

/-- The arithmetic leaves a partial claim in three saved registers and the weighted batch in
scratch. All state bytes are as they were after the header stores. -/
structure Products (s : WhirStateW) (m0 start m : MachineData) : Prop where
  frame : GF m0 m
  agree : Agree start.dmem m.dmem (ptr m0) stateBytes (fun _ ↦ False)
  claim : claimRegs m = s.claim + lam m0 * ood m0
  batch : EWAt m.dmem (fb m0) ((lam m0).square * bat m0)
  x21 : m.regs.X21 = s.glued.size.toUInt64
  x25 : m.regs.X25 = m0.regs.X0

private theorem keep_call_reg {m m' : MachineData} (h : Saved m m') {r : XReg}
    (hr : calleeSaved r = true) : m'.regs.getXReg r = m.regs.getXReg r := h.1 r hr

variable [Host] {k : Nat} {s : WhirStateW} {p : Array EW} {qs : Array UInt64}
  {m0 : MachineData}

/-- Apply the exact address ABI for the two multiplications and the square. -/
theorem products_step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hpre : GlueLevelPre s p qs m0) {R : MachineState → Prop} {st : MachineState}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel)
    (hret : retOf st.data = Host.addrOf (k + b2Offset)) (h : Header s m0 st.data)
    (cont : ∀ m, Products s m0 st.data m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b4Offset)⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hs, -, -, -, -, hw, hinput⟩ := hpre
  have hla := hinput m0.regs.X1 (by simp)
  have hoo := hinput m0.regs.X2 (by simp)
  have hba := hinput m0.regs.X3 (by simp)
  have hmulS : 112 + ewMulStack ≤ glueLevelStack := by native_decide
  have hsqS : 112 + ewSquareStack ≤ glueLevelStack := by native_decide
  have hpre1 : EWMulPre st.data := by
    refine ⟨h.frame.stackOk hs (by native_decide) hmulS, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.x0]; exact readable_scratch h.frame hs (by native_decide)
    · rw [h.x0]; exact offStack_scratch h.frame hs (by native_decide) hmulS
    · rw [h.x1]; exact h.frame.readable hla.1.1
    · rw [h.x1]; exact h.frame.offStack hs hmulS hla.1.2
    · rw [h.x2]; exact h.frame.readable hoo.1.1
    · rw [h.x2]; exact h.frame.offStack hs hmulS hoo.1.2
  refine Eventually.bind (Spec.apply hmul hpc hpre1) fun ⟨m1, pc1⟩ ⟨hpc1, hpost1⟩ ↦ ?_
  simp only at hpc1 hpost1
  have hp1 : EWAt m1.dmem (atFrame m0 24) (lam m0 * ood m0) := by
    rw [← h.x0]; apply hpost1.1
    · rw [h.x1]; exact keep_input h.frame hs hla.1 hw.1.2 hla.2
    · rw [h.x2]; exact keep_input h.frame hs hoo.1 hw.1.2 hoo.2
  have hc1 := hpost1.2.1
  rw [h.x0] at hc1
  have hf1 := frame_scratch_call h.frame hs (by native_decide) hmulS hc1 hpost1.2.2
  have ha1 := scratch_agree h.frame hs hw (by native_decide) hmulS hc1
  rw [hret] at hpc1
  have hk2 := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  let env2 := Env.ofMachine m1 [(fb m0, 112)]
  refine exec_at hk2 run_b2 (wf_frame hf1 hs) hpc1 (match_frame hf1 hs) fun st2 hm2 hpc2 ↦ ?_
  have hd2 : st2.data.dmem = m1.dmem := hm2.dmem_eq (wf_frame hf1 hs) rfl
  have hf2 := Frame.of_regs hf1 (match_frame hf1 hs) hm2 (wf_frame hf1 hs) rfl (by native_decide) rfl
  have x02 : st2.data.regs.X0.toBitVec = atFrame m0 24 := hm2.regs .X0 _ rfl
  have keep2 {r} (hr : calleeSaved r = true) (hr' : (after b2 frameS).reg r = some (.reg r)) :
      st2.data.regs.getXReg r = st.data.regs.getXReg r := by
    rw [after_eq run_b2] at hr'
    exact (rv hm2 hr').trans (keep_call_reg hpost1.2.2 hr)
  have x12 : st2.data.regs.X1 = m0.regs.X1 :=
    (rv hm2 (r := .X1) rfl).trans ((keep_call_reg hpost1.2.2 (r := .X20) rfl).trans h.x20)
  have hclaim2 : claimRegs st2.data = s.claim + lam m0 * ood m0 := by
    obtain ⟨hp0, hp1, hp2⟩ := NativeRustcVm.ewAt_iff.mp hp1
    have hl0 := load_word (env := env2) (r := 0) (off := 24) hp0
    have hl1 := load_word (env := env2) (r := 0) (off := 32) (by rwa [NativeRustcVm.addr_add_add] at hp1)
    have hl2 := load_word (env := env2) (r := 0) (off := 40) (by rwa [NativeRustcVm.addr_add_add] at hp2)
    have hx22 : env2.regs .X22 = s.claim.c0.toBitVec := congrArg UInt64.toBitVec
      ((keep_call_reg hpost1.2.2 (r := .X22) rfl).trans h.x22)
    have hx23 : env2.regs .X23 = s.claim.c1.toBitVec := congrArg UInt64.toBitVec
      ((keep_call_reg hpost1.2.2 (r := .X23) rfl).trans h.x23)
    have hx24 : env2.regs .X24 = s.claim.c2.toBitVec := congrArg UInt64.toBitVec
      ((keep_call_reg hpost1.2.2 (r := .X24) rfl).trans h.x24)
    change (⟨st2.data.regs.getXReg .X22, st2.data.regs.getXReg .X23, st2.data.regs.getXReg .X24⟩ : EW) = _
    rw [rv hm2 (r := .X22) rfl, rv hm2 (r := .X23) rfl, rv hm2 (r := .X24) rfl]
    sym_simp
    rw [hl0, hl1, hl2, hx22, hx23, hx24, BitVec.xor_comm _ s.claim.c0.toBitVec,
      BitVec.xor_comm _ s.claim.c1.toBitVec, BitVec.xor_comm _ s.claim.c2.toBitVec]
    rfl
  have hpre2 : EWSquarePre st2.data := by
    refine ⟨hf2.stackOk hs (by native_decide) hsqS, ?_, ?_, ?_, ?_⟩
    · rw [x02]; exact readable_scratch hf2 hs (by native_decide)
    · rw [x02]; exact offStack_scratch hf2 hs (by native_decide) hsqS
    · rw [x12]; exact hf2.readable hla.1.1
    · rw [x12]; exact hf2.offStack hs hsqS hla.1.2
  simp only [PcOk, Nat.add_assoc, b2_next] at hpc2
  refine Eventually.bind (Spec.apply hsq hpc2.1 hpre2) fun ⟨m2, pc2⟩ ⟨hpc3, hpost2⟩ ↦ ?_
  simp only at hpc3 hpost2
  have hp2 : EWAt m2.dmem (atFrame m0 24) (lam m0).square := by
    rw [← x02]; apply hpost2.1; rw [x12]; exact keep_input hf2 hs hla.1 hw.1.2 hla.2
  have hc2 := hpost2.2.1
  rw [x02] at hc2
  have hf3 := frame_scratch_call hf2 hs (by native_decide) hsqS hc2 hpost2.2.2
  have ha2 := scratch_agree hf2 hs hw (by native_decide) hsqS hc2
  rw [hpc2.2] at hpc3
  have hk3 := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk3 run_b3 (wf_frame hf3 hs) hpc3 (match_frame hf3 hs) fun st3 hm3 hpc4 ↦ ?_
  have hd3 := hm3.dmem_eq (wf_frame hf3 hs) rfl
  have hf4 := Frame.of_regs hf3 (match_frame hf3 hs) hm3 (wf_frame hf3 hs) rfl (by native_decide) rfl
  have x03 : st3.data.regs.X0.toBitVec = atFrame m0 0 := hm3.regs .X0 _ rfl
  have x13 : st3.data.regs.X1.toBitVec = atFrame m0 24 := hm3.regs .X1 _ rfl
  have keep3 {r} (hr : calleeSaved r = true) (hr' : (after b3 frameS).reg r = some (.reg r)) :
      st3.data.regs.getXReg r = st2.data.regs.getXReg r := by
    rw [after_eq run_b3] at hr'
    exact (rv hm3 hr').trans (keep_call_reg hpost2.2.2 hr)
  have x23 : st3.data.regs.X2 = m0.regs.X3 :=
    (rv hm3 (r := .X2) rfl).trans ((keep_call_reg hpost2.2.2 (r := .X19) rfl).trans
      ((keep2 (r := .X19) rfl rfl).trans h.x19))
  have hpre3 : EWMulPre st3.data := by
    refine ⟨hf4.stackOk hs (by native_decide) hmulS, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x03]; exact readable_scratch (o := 0) hf4 hs (by native_decide)
    · rw [x03]; exact offStack_scratch (o := 0) (n := 24) hf4 hs (by native_decide) hmulS
    · rw [x13]; exact readable_scratch hf4 hs (by native_decide)
    · rw [x13]; exact offStack_scratch hf4 hs (by native_decide) hmulS
    · rw [x23]; exact hf4.readable hba.1.1
    · rw [x23]; exact hf4.offStack hs hmulS hba.1.2
  simp only [PcOk, Nat.add_assoc, b3_next] at hpc4
  refine Eventually.bind (Spec.apply hmul hpc4.1 hpre3) fun ⟨m3, pc3⟩ ⟨hpc5, hpost3⟩ ↦ ?_
  simp only at hpc5 hpost3
  have hp3 : EWAt m3.dmem (fb m0) ((lam m0).square * bat m0) := by
    have hout := x03.trans (NativeRustcVm.Transcript.off_zero (fb m0))
    rw [← hout]; apply hpost3.1
    · rw [x13, hd3]; exact hp2
    · rw [x23]; exact keep_input hf4 hs hba.1 hw.1.2 hba.2
  have hc3 := hpost3.2.1
  rw [x03] at hc3
  have hf5 := frame_scratch_call (o := 0) hf4 hs (by native_decide) hmulS hc3 hpost3.2.2
  have ha3 := scratch_agree (o := 0) hf4 hs hw (by native_decide) hmulS hc3
  rw [hpc5, hpc4.2]
  refine cont m3 ⟨hf5, ?_, ?_, hp3, ?_, ?_⟩
  · rw [hd2] at ha2
    rw [hd3] at ha3
    exact agree_mono (agree_trans (agree_trans ha1 ha2) ha3) (by simp)
  · have hh {r} (hr : calleeSaved r = true) (hr' : (after b3 frameS).reg r = some (.reg r)) :
        m3.regs.getXReg r = st2.data.regs.getXReg r := (keep_call_reg hpost3.2.2 hr).trans (keep3 hr hr')
    change (⟨m3.regs.getXReg .X22, m3.regs.getXReg .X23, m3.regs.getXReg .X24⟩ : EW) = _
    rw [hh (r := .X22) rfl rfl, hh (r := .X23) rfl rfl, hh (r := .X24) rfl rfl]
    exact hclaim2
  · exact ((keep_call_reg hpost3.2.2 (r := .X21) rfl).trans (keep3 rfl rfl)).trans
      ((keep2 rfl rfl).trans h.x21)
  · exact ((keep_call_reg hpost3.2.2 (r := .X25) rfl).trans (keep3 rfl rfl)).trans
      ((keep2 rfl rfl).trans h.x25)

end

end NativeRustcVmArm.Whir.GlueLevel
