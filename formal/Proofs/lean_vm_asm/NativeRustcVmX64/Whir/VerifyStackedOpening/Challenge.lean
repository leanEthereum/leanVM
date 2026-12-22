module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Sample
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- The `TState` across a block writing its surrounding frame only. -/
theorem Ok.ts_block (h : Parts a s layout target coefficients point slices cs z value m0)
    {d d' : Mem 64} {s' : TState} (hts : TStateAt d (tA m0) a s') (hk : Keeps d d')
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (fb m0) 560)) :
    TStateAt d' (tA m0) a s' :=
  hts.frame hk (fun _ hq ↦ h.frame_not_t (inRange_mono hq (by native_decide))) hs

end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

private theorem prepare_squeeze (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ [])
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hc : CB a s cs m0 st.data)
    (hrun : exec b regS = exec b3 regS) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + j + b.length) → Ok m0 st'.data 8 →
      TStateAt st'.data.dmem (tA m0) a (sq s).2 →
      NativeRustcVm.EWAt st'.data.dmem (off (fb m0) 344) (sq s).1 →
      FW st'.data.dmem m0 (fwSq m0) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hwf := hc.ok.wf0 h (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + j + b.length)).toBitVec)
  refine h.run hp hb hne hpc hc.ok hwf hc.ok.m_reg (hrun.trans run_b3)
    (o := 0) (by native_decide) (by native_decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have hts1 := Ok.ts_block h hc.ts (hm1.kept hwf) hs1
  have w56 := fw_write hm1 (o := 56) (by omega) (v := .reg .r8) (by native_decide)
  have hfw : FW st1.data.dmem m0 (fwSq m0) := by
    have hkept := FW.block_os hwf hm1 rfl (FW.cons hc.lay (FW.cons hc.ring (FW.nil _ _)))
      [48, 64] rfl (by native_decide)
    exact FW.cons (hkept.get (by simp)) (FW.cons (hc.r8 ▸ w56) (FW.cons (hkept.get (by simp)) (FW.nil _ _)))
  have hsi : reg st1.data .rsi = tA m0 := (hm1.regs .rsi _ rfl).trans hc.rbx
  have hdi : reg st1.data .rdi = off (fb m0) 344 := hm1.regs .rdi _ rfl
  refine h.squeeze hsq hok1 hts1 hsi hdi hpc1 fun st' hpc' hok' ht' hw' hsave hsame ↦ ?_
  have hf' := hfw.call_local (by decide : 344 + 24 ≤ 568) hsame (by
    intro p hp
    simp only [fwSq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (dsimp only [Prod.fst]; native_decide))
  exact cont st' hpc' hok' ht' hw' hf' fun r hr ↦
    (hsave.1 r hr).trans (regKeep hm1 r (by cases r <;> first | rfl | exact absurd hr (by native_decide)))

private theorem ready_of {st st' : MachineData} (hc : CB a s cs m0 st)
    (hok : Ok m0 st' 8) (ht : TStateAt st'.dmem (tA m0) a (sq s).2)
    (hw : NativeRustcVm.EWAt st'.dmem (off (fb m0) 344) (sq s).1)
    (hf : FW st'.dmem m0 (fwSq m0)) (hn : (reg st' .r13).toNat = cntOf layout cs)
    (hr : ∀ r, calleeSaved r = true → r ≠ .r13 → reg st' r = reg st r) :
    AtB23 a s layout cs m0 st' :=
  ⟨hok, ht, hw, hf, (hr .r12 rfl (by native_decide)).trans hc.r12, hn,
    (hr .r14 rfl (by native_decide)).trans hc.r14, (hr .r15 rfl (by native_decide)).trans hc.r15,
    (hr .rbp rfl (by native_decide)) ▸ hc.rbp, (hr .rbx rfl (by native_decide)).trans hc.rbx⟩

/-- With column claims, the count checks enclose the challenge call. -/
theorem sample_b20 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b20Offset))
    (hA : AtB20 a s layout cs m0 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b23Offset) → AtB23 a s layout cs m0 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hn := h.n_le
  have hP := placedOf_le_self (layout := layout) (cs := cs) cs.size
  have hbound : cntOf layout cs ≤ 162 := by unfold cntOf; omega
  refine h.cbRun hp b20_in_code (List.cons_ne_nil _ _) hpc hA.cb run_b20 (by native_decide) rfl
    (by native_decide) fun st1 hc1 _ hm1 hpc1 ↦ ?_
  have hX : ((Sym.bin .add .W64 (.lit 2) (.reg .r13)).eval (frameEnv m0 st.data 560 []
      (fun _ ↦ 0) (Host.addrOf (k + b20Offset + b20.length)).toBitVec)).toNat = cntOf layout cs := by
    rw [eval_add64]
    show (BitVec.ofNat 64 2 + reg st.data .r13).toNat = _
    have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
    rw [toNat_add_small (by rw [h2, hA.r13]; omega), h2, hA.r13]
    unfold cntOf
    omega
  have h13 : (reg st1.data .r13).toNat = cntOf layout cs := by
    rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ rfl]; exact hX
  simp only [PcOk] at hpc1
  rw [eval_gt _ (by native_decide), hX] at hpc1
  simp only [show ¬ (512 < cntOf layout cs) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine prepare_squeeze h hp hsq b21_in_code (List.cons_ne_nil _ _)
    (hpc1.trans (by rw [Nat.add_assoc, b20_next])) hc1 (by native_decide)
    fun st2 hpc2 hok2 ht2 hw2 hf2 hr2 ↦ ?_
  have hpc2' : st2.pc = Host.addrOf (k + b22Offset) := hpc2.trans (by rw [Nat.add_assoc, b21_next])
  refine h.run hp b22_in_code (List.cons_ne_nil _ _) hpc2' hok2 (vars := fun _ ↦ 0)
    (hok2.wf0 h) hok2.m_reg run_b22 (o := 8) (by native_decide) (by native_decide)
    fun st3 hok3 _ hm3 hpc3 ↦ ?_
  have hd := hm3.dmem_eq (hok2.wf0 h) rfl
  simp only [PcOk] at hpc3
  rw [eval_gt _ (by native_decide)] at hpc3
  change st3.pc = (if decide (162 < (reg st2.data .r13).toNat) then _ else _) at hpc3
  rw [hr2 .r13 rfl, h13] at hpc3
  simp only [show ¬ (162 < cntOf layout cs) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
  have rr : ∀ r, calleeSaved r = true → reg st3.data r = reg st1.data r := fun r hr ↦
    (regKeep hm3 r (by cases r <;> first | rfl | exact absurd hr (by native_decide))).trans (hr2 r hr)
  exact cont st3 (hpc3.trans (by rw [Nat.add_assoc, b22_next]))
    (ready_of hc1 hok3 (hd.symm ▸ ht2) (hd.symm ▸ hw2) (hd.symm ▸ hf2)
      ((rr .r13 rfl).symm ▸ h13) (fun r hr _ ↦ rr r hr))

/-- With no column claims, the challenge is sampled and the batch count is two. -/
theorem sample_b3 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hc : CB a s cs m0 st.data) (hz : cs.size = 0) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b23Offset) → AtB23 a s layout cs m0 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hcnt : cntOf layout cs = 2 := by unfold cntOf placedOf; rw [hz]; simp
  refine prepare_squeeze h hp hsq b3_in_code (List.cons_ne_nil _ _) hpc hc rfl
    fun st2 hpc2 hok2 ht2 hw2 hf2 hr2 ↦ ?_
  have hpc2' : st2.pc = Host.addrOf (k + b4Offset) := hpc2.trans (by rw [Nat.add_assoc, b3_next])
  refine h.run hp b4_in_code (List.cons_ne_nil _ _) hpc2' hok2 (vars := fun _ ↦ 0)
    (hok2.wf0 h) hok2.m_reg run_b4 (o := 8) (by native_decide) (by native_decide)
    fun st3 hok3 _ hm3 hpc3 ↦ ?_
  have hd := hm3.dmem_eq (hok2.wf0 h) rfl
  simp only [PcOk] at hpc3
  rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_18_at] at hpc3
  refine cont st3 hpc3 (ready_of hc hok3 (hd.symm ▸ ht2) (hd.symm ▸ hw2) (hd.symm ▸ hf2) ?_ ?_)
  · rw [show reg st3.data .r13 = 2#64 from hm3.regs .r13 _ rfl, hcnt]; rfl
  · intro r hr hn
    exact (regKeep hm3 r (by cases r <;> first | rfl | exact absurd rfl hn | exact absurd hr (by native_decide))).trans (hr2 r hr)

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
