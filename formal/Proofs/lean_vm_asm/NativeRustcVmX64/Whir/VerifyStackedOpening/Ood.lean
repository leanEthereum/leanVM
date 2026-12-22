module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.TgtLoop

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening

public section

private theorem ew_add_cancel (a b : EW) : (a + b) + a = b := by
  cases a with
  | mk a0 a1 a2 =>
    cases b with
    | mk b0 b1 b2 =>
      change (⟨(a0 ^^^ b0) ^^^ a0, (a1 ^^^ b1) ^^^ a1, (a2 ^^^ b2) ^^^ a2⟩ : EW) = ⟨b0,b1,b2⟩
      rw [UInt64.xor_comm a0 b0, UInt64.xor_comm a1 b1, UInt64.xor_comm a2 b2]
      simp [UInt64.xor_assoc]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- The remaining scale multiplies the out-of-domain value, completing the batched target. -/
theorem ood_b39 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b39Offset))
    (hc : Acc a s layout target cs value m0 cs.size st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b43Offset) → AtB43 a s layout target cs value m0 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let j := 1 + placedOf layout cs cs.size
  obtain ⟨hj, hclaim⟩ := claim_eq s layout target cs value
  have hj' : j < cntOf layout cs := (length_scalesOf ..) ▸ hj
  have hne : off (scA m0) (8 + 24 * (1 + placedOf layout cs cs.size)) ≠
      off (scA m0) (8 + 24 * cntOf layout cs) := h.scale_ne_end hj'
  let E := frameEnv m0 st.data 560 [(rspOf m0 + 8#64, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + b39Offset + b39.length)).toBitVec
  have hwf : E.WF := hc.ok.wf1 h h.arg_ok.1 h.arg_ok.2.1 h.arg_ok.2.2
  have hm : Match E argS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hc.ok.fr.rsp_eval, trivial⟩ trivial trivial argAl_ok
  refine h.run hp b39_in_code (List.cons_ne_nil _ _) hpc hc.ok hwf hm run_b39 (o := 8)
    (by native_decide) (by native_decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have he1 : reg st1.data .r14 = oA m0 :=
    (hm1.regs .r14 _ rfl).trans (hc.ok.argLoad h (i := 0) (by native_decide))
  have hload : E.load 0 72 8 = off (scA m0) (8 + 24 * cntOf layout cs) :=
    fw_load hc.fw (o := 72) (v := UInt64.ofBitVec (off (scA m0) (8 + 24 * cntOf layout cs))) (by simp [fwA])
  simp only [PcOk] at hpc1
  rw [eval_eq64] at hpc1
  change st1.pc = (if decide ((reg st.data .r15).toNat = (E.load 0 72 8).toNat) then _ else _) at hpc1
  rw [hc.r15, hload] at hpc1
  simp only [BitVec.toNat_inj] at hpc1
  simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hc1 := hc.blk h hwf hm1 hok1 hs1 rfl (by native_decide) (by native_decide)
  let E1 := scEnv m0 st1.data j (Host.addrOf (k + b40Offset + b40.length)).toBitVec
  have hwf1 : E1.WF := hok1.sc_wf h hj'
  have hm1' : Match E1 scaleS st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hok1.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st1.data .r15 = off (scA m0) (8 + 24 * j) + 0#64
        rw [BitVec.add_zero]; exact hc1.r15, trivial⟩
  refine h.run hp b40_in_code (List.cons_ne_nil _ _) (hpc1.trans (by rw [Nat.add_assoc, b39_next]))
    hok1 hwf1 hm1' run_b40 (o := 8) (by native_decide) (by native_decide) fun st2 hok2 hs2 hm2 hpc2 ↦ ?_
  have hc2 := hc1.blk h hwf1 hm2 hok2 hs2 rfl (by native_decide) (by native_decide)
  have hsc2 := scale_spill (m0 := m0) (st := st1.data) (j := j) hm2 hc1.out hj (by native_decide) (by native_decide) (by native_decide)
  simp only [PcOk] at hpc2
  rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_35_at] at hpc2
  let E2 := frameEnv m0 st2.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b42Offset + b42.length)).toBitVec
  have hwf2 : E2.WF := hok2.wf0 h
  refine h.run hp b42_in_code (List.cons_ne_nil _ _) hpc2 hok2 hwf2 hok2.m_reg run_b42 (o := 0)
    (by native_decide) (by native_decide) fun st3 hok3 hs3 hm3 hpc3 ↦ ?_
  have f3 := FW.block_os hwf2 hm3 rfl hc2.fw [48, 56, 64, 80, 112, 72, 88, 96, 104] rfl (by native_decide)
  have sc3 := FW.block_os hwf2 hm3 rfl (fw_ew.mpr hsc2) [128, 136, 144] rfl (by native_decide)
  have out3 := Outs.keep h hc2.out (hm3.kept hwf2) (h.blk_stack hs3)
  have e3_14 := (regKeep hm3 .r14 rfl).trans ((regKeep hm2 .r14 rfl).trans he1)
  have e3_15 : reg st3.data .r15 = layA m0 :=
    (hm3.regs .r15 _ rfl).trans (show E2.load 0 48 8 = layA m0 from
      fw_load hc2.fw (o := 48) (v := UInt64.ofBitVec (layA m0)) (by simp [fwA, fwL]))
  have e3_si : reg st3.data .rsi = off (fb m0) 128 := hm3.regs .rsi _ rfl
  have e3_dx : reg st3.data .rdx = off (oA m0) 728 := by
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ rfl, eval_add64]
    change reg st2.data .r14 + 728#64 = _
    rw [regKeep hm2 .r14 rfl, he1]
  have hw : NativeRustcVm.EWAt st3.data.dmem (reg st3.data .rdx) value := by
    rw [e3_dx]
    have heq : NativeRustcVm.EWAt m0.dmem (off (oA m0) 728) value := h.ood.2
    apply NativeRustcVm.BytesAt.of_sameOutside heq hok3.so
    intro i hi
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [off_add]
    apply h.in_not_wr mem_ood
    exact inRange_off_self (b := oA m0) (N := 752) (by omega)
      (by native_decide)
  have hN : 560 + ewMulStack ≤ verifyStackedOpeningStack := by native_decide
  have hr : EWArgOk st3.data (off (oA m0) 728) ewMulStack :=
    h.ew_arg_input hok3 (r := ⟨oA m0, NativeRustcVm.Layout.eqClaimBytes⟩) (o := 728)
      hN mem_ood (by change 728 + 24 ≤ 752; native_decide)
  refine h.mul hmul hok3 hpc3 (o := 368) (by native_decide) (by native_decide) (hm3.regs .rdi _ rfl)
    (e3_si ▸ h.ew_arg_local hok3 (by native_decide) (by native_decide) hN) (e3_dx ▸ hr) ?_
  intro st4 hpc4 hok4 hprod hsv4 hs4 hf4
  rw [e3_si, NativeRustcVm.ewOf_of_ewAt (fw_ew.mp sc3), NativeRustcVm.ewOf_of_ewAt hw] at hprod
  have f4 := f3.call_local (by decide : 368 + 24 ≤ 568) hf4 (by
    intro p hp
    simp only [fwA, fwL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [Prod.fst]; native_decide))
  refine cont st4 (hpc4.trans (by rw [Nat.add_assoc, b42_next]))
    ⟨hok4, Outs.keep h out3 hsv4.2 hs4, f4,
      (hsv4.1 .r12 rfl).trans ((regKeep hm3 .r12 rfl).trans hc2.r12),
      (hsv4.1 .rbp rfl).trans ((regKeep hm3 .rbp rfl).trans hc2.rbp),
      (hsv4.1 .rbx rfl).trans ((regKeep hm3 .rbx rfl).trans hc2.rbx), ?_,
      (hsv4.1 .r14 rfl).trans e3_14, (hsv4.1 .r15 rfl).trans e3_15⟩
  rw [hclaim, ew_add_cancel]
  exact hprod

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
