module

public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Mid

/-! Save the instance count and build the claim's point in the frame. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (BufEWAt WordAt)

@[expose] public section

/-- The claim's point: the instance's coordinates from four on, then the segment. -/
def pointOf (inst segment : Array EW) : Array EW := inst.extract 4 inst.size ++ segment

/-- At `b29`, both claim buffers are ready to copy out. -/
structure PDone (m0 : MachineData) (inst segment output : Array EW) (st : MachineData) : Prop where
  ctx : ClaimCtx m0 output st
  mu : BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 104) 16 (eqKernel (inst.extract 0 4)).toList
  pt : BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 496) 30 (pointOf inst segment).toList

end

set_option linter.concreteInstances false

private theorem extract_from (xs : Array EW) (n : Nat) :
    xs.extract n xs.size = (xs.toList.drop n).toArray := by
  apply Array.toList_inj.mp
  simp [Array.toList_extract, List.extract]

variable {inst segment output : Array EW} {m0 st st' : MachineData}

private theorem keep_mu [Labels] (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    (hmu : BufEWAt st.dmem (fbA m0 + BitVec.ofNat 64 104) 16 (eqKernel (inst.extract 0 4)).toList)
    {n : Nat} (hn : n < 2 ^ 63) {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (fbA m0 + BitVec.ofNat 64 496) 728 p ∨ InRange (stackBelow st n) n p) :
    BufEWAt st'.dmem (fbA m0 + BitVec.ofNat 64 104) 16 (eqKernel (inst.extract 0 4)).toList :=
  NativeRustcVm.Layout.BufEWAt.of_same hmu
    (local_same hpre hb (o := 104) (n := 392) (o' := 496) (n' := 728) (by native_decide) hn
      (by native_decide) (by native_decide) hs (fun p h => (hR p h).elim (fun h => Or.inr (Or.inr h)) Or.inl)) (by native_decide)

variable [Host] {k : Nat}

/-- Save the instance buffer length, then zero the point buffer. -/
private theorem init_buffers (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b24Offset)) (h : MDone m0 inst output s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b25Offset) ∧
      ClaimCtx m0 output s'.data ∧ s'.data.regs.X24.toNat = inst.size - 4 ∧
      BufEWAt s'.data.dmem (fbA m0 + BitVec.ofNat 64 104) 16 (eqKernel (inst.extract 0 4)).toList ∧
      WordAt s'.data.dmem (fbA m0 + BitVec.ofNat 64 496) 0) s := by
  have hwf := body_wf hpre h.ctx.body
  have hm := body_match hpre h.ctx.body
  have hfw := (frame_word_ok hpre).2
  refine exec_at (b24_in_code.trans hp.1 (by simp [b24])) e24 hwf hpc hm fun s1 hm1 hc1 => ?_
  have hb1 := h.ctx.body.write_local (lo := 1248) hpre.1 (by native_decide) slots_le (by native_decide) (wsOff hpre)
    hm hm1 hwf rfl all_slots (by native_decide) fun _ hw => Or.inr
      (Written.inRange_le (r := 0) rfl hfw (by native_decide) (by native_decide) hw)
  have hctx1 := h.ctx.keep hpre hb1 (n := 0) (o := 104) (k := 8) (by native_decide) (by native_decide) (by native_decide)
    (hm1.sameOutside hwf) fun _ hw => Or.inl
      (Written.inRange_sub (r := 0) (lo := 104) (hi := 112) rfl hfw (by native_decide) (by native_decide) hw)
  have hmus := mu_size (inst := inst) hpre.2.2.2.1
  have hcnt : WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 104) (eqKernel (inst.extract 0 4)).toList.length.toUInt64 := by
    have hw := Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 104) (v := .reg .X1) rfl (by native_decide) (by native_decide)
    change WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 104) s.data.regs.X1 at hw
    rw [Array.length_toList, hmus, ← h.x1, Nat.toUInt64, UInt64.ofNat_toNat]
    exact hw
  have hmu1 : BufEWAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 104) 16 (eqKernel (inst.extract 0 4)).toList := by
    refine ⟨by rw [Array.length_toList, hmus], hcnt, ?_⟩
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.Layout.BytesAt.of_same h.mu
      (written_same hm1 hwf rfl (r := 0) rfl hfw (o := 112) (n := 384) (by native_decide) (by native_decide))
      (by rw [length_flatMap_ewBytes, Array.length_toList, hmus])
  have hx0 : s1.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 496 := hm1.regs .X0 (.ptr 0 496) rfl
  have hx1 : s1.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (hm1.regs .X1 (.lit 0) rfl)
  have hx2 : s1.data.regs.X2.toNat = 728 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 728) rfl)
  refine call_then hc1 hset (by rw [MemsetPre, hx0, hx2]; exact local_readable hpre hb1 (by native_decide))
    fun s2 hc2 ⟨_, hb, hs, hsv⟩ => ?_
  rw [hx0, hx2] at hs
  change BytesAt s2.data.dmem s1.data.regs.X0.toBitVec (List.replicate s1.data.regs.X2.toNat s1.data.regs.X1.toUInt8) at hb
  rw [hx0, hx1, hx2] at hb
  have hz : WordAt s2.data.dmem (fbA m0 + BitVec.ofNat 64 496) 0 := by
    change BytesAt s2.data.dmem _ (NativeRustcVm.wordBytes 0)
    rw [show NativeRustcVm.wordBytes 0 = (List.replicate 728 (0 : UInt64).toUInt8).take 8 by native_decide]
    exact NativeRustcVm.BytesAt.take hb 8
  have hk := KeccakGkr.Match.regs_keep hm hm1 [.X24] (by native_decide)
  refine .done _ ⟨by simpa [Nat.add_assoc, b24_next] using hc2,
    hctx1.local_call hpre (n := 0) (by native_decide) (by native_decide) (by native_decide) hs (fun _ hw => Or.inl hw) hsv,
    ?_, keep_mu hpre hb1 hmu1 (n := 0) (by native_decide) hs (fun _ hw => Or.inl hw), hz⟩
  show (s2.data.regs.getXReg .X24).toNat = _
  rw [hsv.1 _ rfl, hk _ (by simp)]
  exact h.x24

/-- Append the instance suffix followed by the single segment coordinate. -/
public theorem tail (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b24Offset)) (h : MDone m0 inst output s.data) :
    Eventually (step1 Host.exe)
      (fun s' => s'.pc = Host.addrOf (k + b29Offset) ∧ PDone m0 inst segment output s'.data) s := by
  have hn4 : 4 ≤ inst.size := hpre.2.2.2.1
  have hn30 : inst.size ≤ 30 := hpre.2.2.2.2.1
  have hinst : NativeRustcVm.EWsAt m0.dmem m0.regs.X1.toBitVec inst.toList := hpre.2.2.2.2.2.1
  have hsg : segment.size = 1 := hpre.2.2.2.2.2.2.1
  have hsgm : NativeRustcVm.EWsAt m0.dmem m0.regs.X3.toBitVec segment.toList := hpre.2.2.2.2.2.2.2.1
  have hir : ewsRegion m0.regs.X1.toBitVec inst.size ∈ rsOf m0 inst.size := by simp
  have hsr : ewsRegion m0.regs.X3.toBitVec segment.size ∈ rsOf m0 inst.size := by rw [hsg]; simp
  refine (init_buffers hp hpre hset hpc h).bind fun s0 ⟨hc0, hctx0, hx24, hmu0, hz0⟩ => ?_
  have hwf := body_wf hpre hctx0.body
  have hm := body_match hpre hctx0.body
  refine exec_at (b25_in_code.trans hp.1 (by simp [b25])) e25 hwf hc0 hm fun s1 hm1 hpc1 => ?_
  have hb1 := hctx0.body.of_block hm hm1 hwf rfl all_slots (by native_decide)
  have hd1 := hm1.dmem_eq hwf rfl
  have hctx1 := hctx0.of_dmem hb1 hd1
  have hz : WordAt s1.data.dmem (fbA m0 + BitVec.ofNat 64 496) 0 := hd1.symm ▸ hz0
  have hx0 : s1.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 496 := hm1.regs .X0 (.ptr 0 496) rfl
  have hx1 : s1.data.regs.X1.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * 4) := by
    show (s1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ rfl]
    sym_simp
    exact congrArg (· + 96#64) (hctx0.args.load (o := 32) (r := .X1) (by simp [argSlots]))
  have hx2 : s1.data.regs.X2.toNat = inst.size - 4 := by
    have hh := hm1.regs .X2 (.reg .X24) rfl
    exact (congrArg BitVec.toNat hh).trans hx24
  obtain ⟨hread, -, hdata⟩ := arg_sub hpre hb1 hir hinst (o := 4) (l := inst.size - 4) (by omega) (n := 0) (by native_decide)
  have hslice : slice s1.data s1.data.regs.X1 s1.data.regs.X2 = inst.extract 4 inst.size := by
    unfold slice
    rw [hx1, hx2, hdata, List.take_of_length_le (by simp), extract_from]
  refine call_then hpc1 hext ⟨by rw [hx0, NativeRustcVm.wordOf_of_wordAt hz]; native_decide,
    by rw [hx0]; exact local_readable hpre hb1 (by native_decide), by rw [hx1, hx2]; exact hread,
    by
      rw [hx0, hx1, hx2]
      exact (arg_local_apart' hpre hir (o := 96) (o' := 496) (n' := 728)
        (by show 96 + 24 * (inst.size - 4) ≤ 24 * inst.size; omega) (by native_decide)).symm⟩
    fun s2 hpc2 ⟨hpost, hch2, hsv2⟩ => ?_
  rw [hx0, NativeRustcVm.wordOf_of_wordAt hz, hx2, UInt64.toNat_zero, Nat.zero_add, ite_eq_left (by omega)] at hpost
  obtain ⟨hr2, hpt2⟩ := hpost
  have hbuf0 : NativeRustcVm.bufEWOf s1.data.dmem (fbA m0 + BitVec.ofNat 64 496) = [] := by
    unfold NativeRustcVm.bufEWOf
    rw [NativeRustcVm.wordOf_of_wordAt hz]
    rfl
  rw [hbuf0, hslice, List.nil_append] at hpt2
  rw [hx0] at hch2
  have hc2 := hctx1.local_call hpre (n := bufExtendStack) (by native_decide) (by native_decide) (by native_decide) hch2 (fun _ h => h) hsv2
  have hmu2 := keep_mu hpre hb1 (hd1.symm ▸ hmu0) (n := bufExtendStack) (by native_decide) hch2 (fun _ h => h)
  refine exec_at (b26_in_code.trans hp.1 (by simp [b26])) e26 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 => ?_
  have hc3 := some_pc (congrArg UInt64.toBitVec hr2) hpc3
  have hb3 := hc2.body.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd3 := hm3.dmem_eq (Env.wf_nil _) rfl
  have hctx3 := hc2.of_dmem hb3 hd3
  have hwf3 := body_wf hpre hb3
  have hm3' := body_match hpre hb3
  refine exec_at (b27_in_code.trans hp.1 (by simp [b27])) e27 hwf3 (by simpa [Nat.add_assoc, b26_next] using hc3) hm3'
    fun s4 hm4 hpc4 => ?_
  have hb4 := hb3.of_block hm3' hm4 hwf3 rfl all_slots (by native_decide)
  have hd4 := hm4.dmem_eq hwf3 rfl
  have hctx4 := hctx3.of_dmem hb4 hd4
  have hy0 : s4.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 496 := hm4.regs .X0 (.ptr 0 496) rfl
  have hy1 : s4.data.regs.X1.toBitVec = m0.regs.X3.toBitVec :=
    (hm4.regs .X1 _ rfl).trans (hctx3.args.load (o := 24) (r := .X3) (by simp [argSlots]))
  have hy2 : s4.data.regs.X2.toNat = 1 := congrArg BitVec.toNat (hm4.regs .X2 (.lit 1) rfl)
  have hpt4 : BufEWAt s4.data.dmem (fbA m0 + BitVec.ofNat 64 496) 30 (inst.extract 4 inst.size).toList := by
    change s4.data.dmem = s3.data.dmem at hd4
    rw [hd4, hd3]; exact hpt2
  have hlen : (inst.extract 4 inst.size).toList.length = inst.size - 4 := by simp
  have hcnt4 : (NativeRustcVm.wordOf s4.data.dmem (fbA m0 + BitVec.ofNat 64 496)).toNat = inst.size - 4 := by
    rw [NativeRustcVm.wordOf_of_wordAt hpt4.2.1, Nat.toUInt64,
      UInt64.toNat_ofNat_of_lt' (show _ < UInt64.size by simp [UInt64.size]; omega), hlen]
  obtain ⟨hsl4, hslc4⟩ := arg_slice hpre hb4 hsr hsgm (n := 0) (by native_decide) hy1 (hy2.trans hsg.symm)
  refine call_then hpc4 hext ⟨by rw [hy0, hcnt4]; omega,
    by rw [hy0]; exact local_readable hpre hb4 (by native_decide), hsl4.1,
    by
      rw [hy0, hy1, hy2]
      have hap := arg_local_apart hpre hsr (o := 496) (n := 728) (by native_decide)
      rw [hsg] at hap
      exact hap.symm⟩ fun s5 hpc5 ⟨hpost, hch5, hsv5⟩ => ?_
  rw [hy0, hcnt4, hy2, ite_eq_left (by omega)] at hpost
  obtain ⟨hr5, hpt5⟩ := hpost
  rw [bufEWOf_eq hpt4 (by native_decide), hslc4, ← Array.toList_append] at hpt5
  rw [hy0] at hch5
  have hc5 := hctx4.local_call hpre (n := bufExtendStack) (by native_decide) (by native_decide) (by native_decide) hch5 (fun _ h => h) hsv5
  have hmu5 := keep_mu hpre hb4 (by
    change s4.data.dmem = s3.data.dmem at hd4
    rw [hd4, hd3]; exact hmu2) (n := bufExtendStack) (by native_decide) hch5 (fun _ h => h)
  refine exec_at (b28_in_code.trans hp.1 (by simp [b28])) e28 (Env.wf_nil _) hpc5 (match_nil _)
    fun s6 hm6 hpc6 => ?_
  have hr5' : (s5.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr5
  simp only [PcOk, b28_length, b28Length] at hpc6
  sym_simp at hpc6
  simp only [Env.ofMachine_regs, hr5'] at hpc6
  rw [ite_eq_right (by native_decide)] at hpc6
  have hb6 := hc5.body.of_block (match_nil _) hm6 (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd6 := hm6.dmem_eq (Env.wf_nil _) rfl
  exact .done _ ⟨hpc6, hc5.of_dmem hb6 hd6, hd6.symm ▸ hmu5, hd6.symm ▸ hpt5⟩

end NativeRustcVmArm.KeccakGkr.FirstClaim
