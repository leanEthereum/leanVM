module

public import NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Mid

/-! `first_claim` blocks `b19`–`b22`: finish the instance buffer and build the claim's point. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck

@[expose] public section

/-- The claim's point: the instance's coordinates from four on, then the segment. -/
def pointOf (inst segment : Array EW) : Array EW := inst.extract 4 inst.size ++ segment

/-- At `b23`, both claim buffers are ready to copy out. -/
structure PDone (m0 : MachineData) (inst segment outputWeights : Array EW) (st : MachineData) : Prop where
  ctx : ClaimCtx m0 outputWeights st
  mu : NativeRustcVm.BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 96) 16
    (eqKernel (inst.extract 0 4)).toList
  pt : NativeRustcVm.BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 360) 30 (pointOf inst segment).toList

end

private theorem extract_from (xs : Array EW) (n : Nat) :
    xs.extract n xs.size = (xs.toList.drop n).toArray := by
  apply Array.toList_inj.mp
  simp [Array.toList_extract, List.extract]

variable {inst segment outputWeights : Array EW} {m0 st st' : MachineData}

private theorem keep_extend [Labels] (hpre : FirstClaimPre inst segment outputWeights m0)
    (hc : ClaimCtx m0 outputWeights st)
    (hmu : NativeRustcVm.BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 96) 16
      (eqKernel (inst.extract 0 4)).toList)
    (hch : Changes st st' bufExtendStack (fbA m0 + BitVec.ofNat 64 360) 488) (hsv : Saved st st') :
    ClaimCtx m0 outputWeights st' ∧
      NativeRustcVm.BufEWAt st'.dmem (fbA m0 + BitVec.ofNat 64 96) 16
        (eqKernel (inst.extract 0 4)).toList := by
  have hb' : Body m0 st' := hc.body.call_local (n := bufExtendStack) (lo := 848) hpre.1
    (by decide) slots_le (by decide) (wsOff hpre) hch
    (fun _ h ↦ h.elim (fun h ↦ Or.inr (Or.inr (inRange_mono h (by decide)))) Or.inl) hsv
  exact ⟨hc.keep hpre hb' (n := bufExtendStack) (o := 360) (k := 488) (by decide) (by decide)
    (by decide) hch (fun _ h ↦ h),
    NativeRustcVm.Layout.BufEWAt.of_same hmu
      (local_same hpre hc.body (s := bufExtendStack) (o := 96) (n := 264) (o' := 360) (n' := 488)
        (by decide) (by decide) (by decide) (by decide) hch
        (fun _ h ↦ h.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl)) (by decide)⟩

public section

variable [NativeRustcArm.Host] {k : Nat}

/-- **`b19` to `b23`**: extend the point with the instance suffix and the segment. -/
theorem tail (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b19Offset))
    (hI : MDone m0 inst outputWeights s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b23Offset) ∧ PDone m0 inst segment outputWeights s'.data) s := by
  have hS := hpre.1
  have hws := wsOff hpre
  have hn4 : 4 ≤ inst.size := hpre.2.2.2.1
  have hn30 : inst.size ≤ 30 := hpre.2.2.2.2.1
  have hinst : NativeRustcVm.EWsAt m0.dmem m0.regs.X1.toBitVec inst.toList :=
    hpre.2.2.2.2.2.1
  have hsg : segment.size = 1 := hpre.2.2.2.2.2.2.1
  have hsgm : NativeRustcVm.EWsAt m0.dmem m0.regs.X3.toBitVec segment.toList :=
    hpre.2.2.2.2.2.2.2.1
  have hir : ewsRegion m0.regs.X1.toBitVec inst.size ∈ rsOf m0 inst.size := by simp
  have hsr : ewsRegion m0.regs.X3.toBitVec segment.size ∈ rsOf m0 inst.size := by rw [hsg]; simp
  have hmus := mu_size hn4
  have hwf := body_wf hpre hI.ctx.body
  have hm := body_match hpre hI.ctx.body
  have hfw := (frame_word_ok hpre).2
  refine exec_at (b19_in_code.trans hp.1 (by simp [b19])) e19 hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 : Body m0 s1.data :=
    hI.ctx.body.write_local (lo := 848) hS (by decide) slots_le (by decide) hws hm hm1 hwf rfl
      all_slots (by decide) fun _ h ↦ Or.inr (Written.inRange_le (r := 0) rfl hfw (by decide)
        (by decide +kernel) h)
  have hc1 := hI.ctx.keep hpre hb1 (n := 0) (o := 96) (k := 752) (by decide) (by decide) (by decide)
    (hm1.sameOutside hwf) fun _ h ↦ Or.inl
      (Written.inRange_sub (r := 0) (lo := 96) (hi := 848) rfl hfw (by decide) (by decide +kernel) h)
  have hcnt : NativeRustcVm.WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 96)
      (eqKernel (inst.extract 0 4)).toList.length.toUInt64 := by
    have h := Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 96) (v := .reg .X1) rfl (by decide)
      (by decide +kernel)
    change NativeRustcVm.WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 96) s.data.regs.X1 at h
    rw [Array.length_toList, hmus, ← hI.x1, Nat.toUInt64, UInt64.ofNat_toNat]
    exact h
  have hmu1 : NativeRustcVm.BufEWAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 96) 16
      (eqKernel (inst.extract 0 4)).toList := by
    refine ⟨by rw [Array.length_toList, hmus], hcnt, ?_⟩
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.Layout.BytesAt.of_same hI.mu
      (written_same hm1 hwf rfl (r := 0) rfl hfw (o := 104) (n := 256) (by decide)
        (by decide +kernel)) (by rw [length_flatMap_ewBytes, Array.length_toList, hmus])
  have hz : NativeRustcVm.WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 360) 0 :=
    Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 360) (v := .lit 0) rfl (by decide)
      (by decide +kernel)
  have hx0 : s1.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 360 := hm1.regs .X0 _ rfl
  have hx1 : s1.data.regs.X1.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (16 * 4) := by
    show (s1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ rfl]
    sym_simp
    exact congrArg (· + 64#64) (hI.ctx.args.load 5 (by show 5 < 10; decide))
  have hx2 : s1.data.regs.X2.toNat = inst.size - 4 := by
    show (s1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ rfl]
    exact hI.x25
  obtain ⟨hread, -, hdata⟩ := arg_sub hpre hb1 hir hinst (o := 4) (l := inst.size - 4) (by omega)
    (n := 0) (by decide)
  have hslice : slice s1.data s1.data.regs.X1 s1.data.regs.X2 = inst.extract 4 inst.size := by
    unfold slice
    rw [hx1, hx2, hdata, List.take_of_length_le (by simp), extract_from]
  refine call_then hpc1 hext ⟨by rw [hx0, NativeRustcVm.wordOf_of_wordAt hz]; decide,
    by rw [hx0]; exact local_readable hpre hb1 (by decide), by rw [hx1, hx2]; exact hread,
    by rw [hx0, hx1, hx2]; exact (arg_local_apart' hpre hir (o := 16 * 4) (o' := 360) (n' := 488)
      (by show 16 * 4 + 16 * (inst.size - 4) ≤ 16 * inst.size; omega) (by decide)).symm⟩
      fun s2 hpc2 hpost2 ↦ ?_
  obtain ⟨hpost, hch2, hsv2⟩ := hpost2
  rw [hx0, NativeRustcVm.wordOf_of_wordAt hz, hx2, UInt64.toNat_zero, Nat.zero_add,
    ite_eq_left (by omega)] at hpost
  obtain ⟨hr2, hpt2⟩ := hpost
  have hbuf0 : NativeRustcVm.bufEWOf s1.data.dmem (fbA m0 + BitVec.ofNat 64 360) = [] := by
    unfold NativeRustcVm.bufEWOf
    rw [NativeRustcVm.wordOf_of_wordAt hz]
    rfl
  rw [hbuf0, hslice, List.nil_append] at hpt2
  rw [hx0] at hch2
  obtain ⟨hc2, hmu2⟩ := keep_extend hpre hc1 hmu1 hch2 hsv2
  have hr2' : (s2.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr2
  refine exec_at (b20_in_code.trans hp.1 (by simp [b20])) e20 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 ↦ ?_
  simp only [PcOk, b20_length, b20Length] at hpc3
  sym_simp at hpc3
  simp only [Env.ofMachine_regs, hr2'] at hpc3
  rw [ite_eq_right (by decide)] at hpc3
  have hb3 := hc2.body.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by decide)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
  have hc3 := hc2.of_dmem hb3 hd3
  -- Append the single segment coordinate.
  have hwf3 := body_wf hpre hb3
  have hm3' := body_match hpre hb3
  refine exec_at (b21_in_code.trans hp.1 (by simp [b21])) e21 hwf3 hpc3 hm3' fun s4 hm4 hpc4 ↦ ?_
  have hb4 := hb3.of_block hm3' hm4 hwf3 rfl all_slots (by decide)
  have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq hwf3 rfl
  have hc4 := hc3.of_dmem hb4 hd4
  have hy0 : s4.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 360 := hm4.regs .X0 _ rfl
  have hy1 : s4.data.regs.X1.toBitVec = m0.regs.X3.toBitVec :=
    (hm4.regs .X1 _ rfl).trans (hc3.args.load 4 (by show 4 < 10; decide))
  have hy2 : s4.data.regs.X2.toNat = 1 := by
    show (s4.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm4.regs .X2 _ rfl]; rfl
  have hpt4 : NativeRustcVm.BufEWAt s4.data.dmem (fbA m0 + BitVec.ofNat 64 360) 30
      (inst.extract 4 inst.size).toList := by rw [hd4, hd3]; exact hpt2
  have hlen : (inst.extract 4 inst.size).toList.length = inst.size - 4 := by simp
  have hcnt4 : (NativeRustcVm.wordOf s4.data.dmem (fbA m0 + BitVec.ofNat 64 360)).toNat =
      inst.size - 4 := by
    rw [NativeRustcVm.wordOf_of_wordAt hpt4.2.1, Nat.toUInt64,
      UInt64.toNat_ofNat_of_lt' (show _ < UInt64.size by simp [UInt64.size]; omega), hlen]
  obtain ⟨hsl4, hslc4⟩ := arg_slice hpre hb4 hsr hsgm (n := 0) (by decide) hy1 (hy2.trans hsg.symm)
  refine call_then hpc4 hext ⟨by rw [hy0, hcnt4]; omega,
    by rw [hy0]; exact local_readable hpre hb4 (by decide), hsl4.1,
    by
      rw [hy0, hy1, hy2]
      have hap := arg_local_apart hpre hsr (o := 360) (n := 488) (by decide)
      rw [hsg] at hap
      exact hap.symm⟩ fun s5 hpc5 hpost5 ↦ ?_
  obtain ⟨hpost, hch5, hsv5⟩ := hpost5
  rw [hy0, hcnt4, hy2, ite_eq_left (by omega)] at hpost
  obtain ⟨hr5, hpt5⟩ := hpost
  rw [bufEWOf_eq hpt4 (by decide), hslc4, ← Array.toList_append] at hpt5
  rw [hy0] at hch5
  obtain ⟨hc5, hmu5⟩ := keep_extend hpre hc4 (by rw [hd4, hd3]; exact hmu2) hch5 hsv5
  have hr5' : (s5.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr5
  refine exec_at (b22_in_code.trans hp.1 (by simp [b22])) e22 (Env.wf_nil _) hpc5 (match_nil _)
    fun s6 hm6 hpc6 ↦ ?_
  simp only [PcOk, b22_length, b22Length] at hpc6
  sym_simp at hpc6
  simp only [Env.ofMachine_regs, hr5'] at hpc6
  rw [ite_eq_right (by decide)] at hpc6
  have hb6 := hc5.body.of_block (match_nil _) hm6 (Env.wf_nil _) rfl all_slots (by decide)
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (Env.wf_nil _) rfl
  exact .done _ ⟨hpc6, hc5.of_dmem hb6 hd6, hd6 ▸ hmu5, hd6 ▸ hpt5⟩

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
