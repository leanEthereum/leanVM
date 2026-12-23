module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Calls
public import NativeRustcVm.Sumcheck.RoundPoly

/-! Save the caller's registers, zero and read the 47 cubic product coefficients. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVmArm.Bus.Gkr (at_pc reg_of)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm (Region EWsAt)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The state just after successfully reading the product. -/
structure AtProduct (m0 : MachineData) (a : Region) (p : Array EW) (s : TState) (m : MachineData) : Prop where
  frame : Body m0 m
  product : EWsAt m.dmem (loc m0 104) p.toList
  ts : TStateAt m.dmem (tA m0) a s
  t : m.regs.getXReg .X21 = m0.regs.X0
  step : m.regs.getXReg .X22 = m0.regs.X2
  logSteps : m.regs.getXReg .X23 = m0.regs.X1
  claim : m.regs.getXReg .X19 = m0.regs.X3
  scratch : m.regs.getXReg .X20 = m0.regs.X4
  start : (m.regs.getXReg .X25).toBitVec = loc m0 104
  inputs : SameOutside m0.dmem m.dmem (fun q ↦
    InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q ∨
      InRange (tA m0) NativeRustcVm.Transcript.tstateBytes q)

/-- Run through the read of the product, or return the model's rejection. -/
theorem entry_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hr : Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (cont : ∀ st p s', st.pc = Host.addrOf (k + b3Offset) → AtProduct m0 a p s' st.data →
      (readScalars 47).run s = some (p, s') → Eventually (step1 Host.exe) (Goal a s c m0) st) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf := Bus.wf_env0 h.1 bounds_frame
  refine exec_at (blk hp b0_in_code (by simp [b0])) e0 hwf rfl
    (Bus.match_entry h.1 bounds_frame (by native_decide)) fun st hm hc ↦ ?_
  have hb : Body m0 st.data := Fr.ofPrologue h.1.2.1 bounds_frame
    hm hwf rfl (by native_decide) slots_hi (by native_decide) (fun _ hw ↦ by cases hw)
  have hx0 : st.data.regs.X0.toBitVec = loc m0 104 := hm.regs .X0 _ rfl
  have hx2 : st.data.regs.X2.toNat = 1128 := congrArg BitVec.toNat (hm.regs .X2 (.lit 1128) rfl)
  have hcall : st.pc = Labels.label NativeRustcVmArm.Vm.Memset.entryLabel ∧
      retOf st.data = Host.addrOf (k + b1Offset) := hc
  refine zero_call h hb hz (o := 104) (n := 1128) (by native_decide) hcall hx0 hx2 fun m1 hb1 hg hk hmem ↦ ?_
  have hts : TStateAt m1.dmem (tA m0) a s := by
    have ht : TStateAt st.data.dmem (tA m0) a s :=
      (pre_ts h).frame (hm.kept hwf) (fun _ hq ↦ Bus.Gkr.frame_not_tstate (ctx h) hq)
        (NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
          Bus.Written.inRange (r := 0) rfl (Bus.frame_mapped h.1 bounds_frame).2 (by native_decide) hq)
    exact ht.frame hk (fun _ hq ↦
      Bus.Gkr.frame_not_tstate (ctx h)
        (range_sub (Bus.frame_mapped h.1 bounds_frame).2 (show 104 + 1128 ≤ frameBytes by native_decide) hq)) hmem
  refine block h hb1 (blk hp b1_in_code (by simp [b1])) e1 rfl rfl (by native_decide)
    fun st2 hb2 hm2 hc2 ↦ ?_
  have ht2 : TStateAt st2.data.dmem (tA m0) a s := (hm2.dmem_eq (wf_fr h hb1) rfl).symm ▸ hts
  have hxT : st2.data.regs.X0.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((reg_of hm2 (r := .X0) (r' := .X21) rfl).trans
      ((hg .X21 rfl).trans (reg_of hm (r := .X21) (r' := .X0) rfl)))
  have hxP : st2.data.regs.X1.toBitVec = loc m0 104 := hm2.regs .X1 _ rfl
  have hnP : st2.data.regs.X2.toNat = 47 := congrArg BitVec.toNat (hm2.regs .X2 (.lit 47) rfl)
  have hread : st2.pc = Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel ∧
      retOf st2.data = Host.addrOf (k + b2Offset) := hc2
  refine read_call h hb2 ht2 hr (o := 104) (n := 47) (by native_decide) hread hxT hxP hnP
    fun m3 hb3 h0 hout hs hmem3 ↦ ?_
  refine block h hb3 (blk hp b2_in_code (by simp [b2])) e2 rfl rfl (by native_decide)
    fun st3 hb4 hm3 hc3 ↦ ?_
  have hd : st3.data.dmem = m3.dmem := hm3.dmem_eq (wf_fr h hb3) rfl
  have branch := branch_at hc3
  cases hrun : (readScalars 47).run s with
  | none =>
    have hbr := branch.1 (by
      have hv : m3.regs.getXReg .X0 = 0 := by rw [hrun] at h0; exact h0
      simp only [Sym.eval, SBool.eval, Env.ofMachine, hv]
      native_decide)
    have he : Labels.label label_37 = Host.addrOf (k + b76Offset) :=
      hp.label (j := b76Offset) label_37_at
    have hrunL : runL s c m0 = none := by unfold runL; rw [run_rest]; exact hrun ▸ rfl
    refine exit hp h (hbr.trans he) hb4 ?_ fun _ _ ht ↦ by rw [hrunL] at ht; cases ht
    rw [hrunL]
    exact UInt64.toBitVec_inj.mp (hm3.regs .X0 (.lit 0) rfl)
  | some out =>
    obtain ⟨p, s'⟩ := out
    have hbr := branch.2 (by
      have hv : m3.regs.getXReg .X0 = 1 := by rw [hrun] at h0; exact h0
      simp only [Sym.eval, SBool.eval, Env.ofMachine, hv]
      native_decide)
    have hpc3 : st3.pc = Host.addrOf (k + b3Offset) := hbr
    obtain ⟨hP, hT⟩ := hout p s' hrun
    have hinputs : SameOutside m0.dmem st3.data.dmem (fun q ↦
        InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q ∨
          InRange (tA m0) NativeRustcVm.Transcript.tstateBytes q) := by
      have hfr := (Bus.frame_mapped h.1 bounds_frame).2
      have hl {q : BitVec 64} (hq : InRange (base m0 frameBytes) frameBytes q) :
          InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q := (ctx h).inRange_frame hq
      let F : BitVec 64 → Prop := fun q ↦
        InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q ∨
          InRange (tA m0) NativeRustcVm.Transcript.tstateBytes q
      have h₀ : SameOutside m0.dmem st.data.dmem F :=
        NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
          Or.inl (hl (Bus.Written.inRange (r := 0) rfl hfr (by native_decide) hq))
      have h₁ : SameOutside st.data.dmem m1.dmem F :=
        NativeRustcVm.SameOutside.mono hmem fun _ hq ↦
          Or.inl (hl (range_sub hfr (show 104 + 1128 ≤ frameBytes by native_decide) hq))
      have h₂ : SameOutside st2.data.dmem m3.dmem F :=
        NativeRustcVm.SameOutside.mono hmem3 fun _ hq ↦
          hq.elim (fun hq ↦ Or.inl ((ctx h).inRange_stack (hb2.at_ h) (by native_decide) hq))
            fun hq ↦ hq.elim (fun hq ↦ Or.inl (hl (range_sub hfr (show 104 + 1128 ≤ frameBytes by native_decide) hq)))
              Or.inr
      have hd₂ : st2.data.dmem = m1.dmem := hm2.dmem_eq (wf_fr h hb1) rfl
      rw [hd₂] at h₂
      rw [hd]
      exact fun q hn ↦ (h₂ q hn).trans ((h₁ q hn).trans (h₀ q hn))
    have keep (r : XReg) (h₁ : calleeSaved r = true)
        (h₂ : st3.data.regs.getXReg r = m3.regs.getXReg r)
        (h₃ : st2.data.regs.getXReg r = m1.regs.getXReg r) :
        st3.data.regs.getXReg r = st.data.regs.getXReg r :=
      h₂.trans ((hs r h₁).trans (h₃.trans (hg r h₁)))
    refine cont st3 p s' hpc3 ⟨hb4, hd.symm ▸ hP, hd.symm ▸ hT, ?_, ?_, ?_, ?_, ?_, ?_, hinputs⟩ hrun
    · exact (keep .X21 rfl (reg_of hm3 (r' := .X21) rfl) (reg_of hm2 (r' := .X21) rfl)).trans
        (reg_of hm (r := .X21) (r' := .X0) rfl)
    · exact (keep .X22 rfl (reg_of hm3 (r' := .X22) rfl) (reg_of hm2 (r' := .X22) rfl)).trans
        (reg_of hm (r := .X22) (r' := .X2) rfl)
    · exact (keep .X23 rfl (reg_of hm3 (r' := .X23) rfl) (reg_of hm2 (r' := .X23) rfl)).trans
        (reg_of hm (r := .X23) (r' := .X1) rfl)
    · exact (keep .X19 rfl (reg_of hm3 (r' := .X19) rfl) (reg_of hm2 (r' := .X19) rfl)).trans
        (reg_of hm (r := .X19) (r' := .X3) rfl)
    · exact (keep .X20 rfl (reg_of hm3 (r' := .X20) rfl) (reg_of hm2 (r' := .X20) rfl)).trans
        (reg_of hm (r := .X20) (r' := .X4) rfl)
    · rw [keep .X25 rfl (reg_of hm3 (r' := .X25) rfl) (reg_of hm2 (r' := .X25) rfl)]
      exact hm.regs .X25 _ rfl

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
