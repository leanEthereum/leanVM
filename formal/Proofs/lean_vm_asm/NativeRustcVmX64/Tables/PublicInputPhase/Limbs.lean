module

public import NativeRustcVmX64.Tables.PublicInputPhase.Calls

namespace NativeRustcVmX64.Tables.PublicInputPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVmX64.Vm.PublicInputPhase
open NativeRustcVm.Layout (ClaimsWAt claimsBytes claimCap)
open LeanVM.Protocol.Verifier (memory0 memory1 memory2)
open NativeRustcVm (EWAt)

@[expose] public section

abbrev chOf (s : TState) : EW := s.sponge.squeeze.1

abbrev PhaseReturn [Host] (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (pub : Vector UInt64 4)
    (cs : Array ColumnClaimW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PublicInputPhasePost a s L pub cs m0 st.data

abbrev MleSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
  MleOfMultilinearEvalPre MleOfMultilinearEvalPost
abbrev PushSpec [Host] := ∀ cs, Spec (Labels.label NativeRustcVmX64.Vm.PushClaim.entryLabel)
  (PushClaimPre cs) (PushClaimPost cs)

abbrev claim0 (s : TState) (L : LayoutW) (pub : Vector UInt64 4) : ColumnClaimW :=
  ⟨memory0, pt (chOf s) (vcOf L), limbValue pub (chOf s) 0⟩
abbrev claim1 (s : TState) (L : LayoutW) (pub : Vector UInt64 4) : ColumnClaimW :=
  ⟨memory1, pt (chOf s) (vcOf L), limbValue pub (chOf s) 1⟩

structure LimbAt (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (cs : Array ColumnClaimW)
    (lo : Nat) (m0 m : MachineData) : Prop where
  fr : St m0 8 m
  rbx : reg m .rbx = reg m0 .rcx
  r14 : reg m .r14 = BitVec.ofNat 64 (max (vcOf L) 1)
  r15 : reg m .r15 = reg m0 .rdx
  ch : EWAt m.dmem (off (fb m0) 64) (chOf s)
  pt : PtW m0 m.dmem (chOf s) lo
  claims : ClaimsWAt m.dmem (reg m0 .rcx) cs
  ts : TStateAt m.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

private theorem failed (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset)) (fr : St m0 8 st.data)
    (hzero : reg st.data .r12 = 0#64) (hn : ¬cs.size + 3 ≤ claimCap)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  refine exitPhase hp h hpc fr ?_ (fun _ _ _ hf ↦ absurd hf hn) hts
  rw [hzero, decide_eq_false hn]
  rfl

private theorem testAl (d : MachineData) {m0 : MachineData} {ret : BitVec 64} :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frameEnv m0 d F [] (fun _ ↦ 0) ret) = decide (boolRet d = 0) :=
  NativeRustcVmX64.Sumcheck.testAl_eq _

private theorem third (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0) (hpush : PushSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset)) (fr : St m0 8 st.data)
    (hbx : reg st.data .rbx = reg m0 .rcx) (h14 : reg st.data .r14 = BitVec.ofNat 64 (max (vcOf L) 1))
    (hpt : PtW m0 st.data.dmem (chOf s) 0)
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rcx) ((cs.push (claim0 s L pub)).push (claim1 s L pub)))
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  obtain ⟨hm, _, hr⟩ := after_eq run_b10 ▸ ok_b10
  have hw := after_eq run_b10 ▸ retSlotCalls.2.2.2.2
  refine pushStep h fr hcl hpt (zero_claimArg h fr) hbx h14 (col := 2) (by native_decide)
    (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hm hw hr rfl hpush hpc
    fun _ st2 _ hpc2 fr2 hres _ _ hs hkeep ↦ ?_
  have ht2 := tstate_keep h hts hkeep hs (fun _ hq ↦ hq)
  obtain ⟨hm11, he11, hr11⟩ := after_eq run_b11 ▸ ok_b11
  refine blk h fr2 (b11_in_code.trans hp.1 (by simp [b11])) run_b11 hm11
    (by rw [he11]; simp) (by rw [hpc2]; rfl) fun st3 fr3 mm _ hc ↦ ?_
  have hd := mm.dmem_eq (wfF h fr2) he11
  have h12 : (reg st3.data .r12).toNat % 256 = boolRet st2.data :=
    (congrArg (fun x : BitVec 64 ↦ x.toNat % 256)
      (mm.regs _ _ (hr11 (.r12, .un .trunc .W32 (.reg .rax)) (by simp)))).trans
      (NativeRustcVmX64.Transcript.trunc32_mod _)
  have hpc3 : st3.pc = Host.addrOf (k + b13Offset) := hc.trans (hp.label label_5_at)
  have hsizes : ((cs.push (claim0 s L pub)).push (claim1 s L pub)).size < claimCap ↔
      cs.size + 3 ≤ claimCap := by simp only [Array.size_push]; omega
  refine exitPhase hp h hpc3 fr3 ?_ ?_ (by rwa [hd])
  · rw [h12]; by_cases hf : cs.size + 3 ≤ claimCap
    · simp only [hsizes.mpr hf, ↓reduceIte] at hres
      rw [hres.1, decide_eq_true hf]; rfl
    · simp only [show ¬_ < claimCap from fun hn ↦ hf (hsizes.mp hn), ↓reduceIte] at hres
      rw [hres, decide_eq_false hf]; rfl
  · intro x s' hr hf
    rw [run_eq] at hr; cases hr
    simp only [hsizes.mpr hf, ↓reduceIte] at hres
    rw [hd, ← push_three]
    exact hres.2

private theorem second (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0)
    (hmle : MleSpec) (hpush : PushSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hi : LimbAt a s L (cs.push (claim0 s L pub)) 0 m0 st.data) :
    Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  obtain ⟨hm, h0, hr, hw, hsmall⟩ := after_eq run_b7 ▸ ok_b7
  refine mleStep h hi.fr hi.r15 hi.ch (i := 1) (by native_decide) (b7_in_code.trans hp.1 (by simp [b7]))
    run_b7 hm h0 hr hw (fun w hp ↦ .inl (hsmall w hp)) hmle hpc
    fun st1 st2 mm hpc2 fr2 hv _ hcs hkeep hs hk ↦ ?_
  have wf := wfPub h hi.fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b7Offset + b7.length)).toBitVec)
  have pt2 := hi.pt.keep fun j hj hj' ↦ (hkeep j (by omega) hj').trans
    (word_block_keep wf mm (writesIn_of_mid hm) (by unfold F; omega)
      fun w hw ↦ .inl ((hsmall w hw).trans (by omega)))
  have bx2 := (hcs .rbx rfl).trans ((mm.regs _ _ (hr (.rbx, .reg .rbx) (by simp [mleRegs]))).trans hi.rbx)
  have e14 := (hcs .r14 rfl).trans ((mm.regs _ _ (hr (.r14, .reg .r14) (by simp [mleRegs]))).trans hi.r14)
  have e15 : reg st2.data .r15 = off (fb m0) 88 :=
    (hcs .r15 rfl).trans ((mm.regs _ _ (hr (.r15, .ptr 0 88) (by simp [mleRegs]))).trans (eval_ptr0 88))
  have cl2 := claims_keep h hs (fun _ hq ↦ hq) hi.claims
  obtain ⟨hm8, _, hr8⟩ := after_eq run_b8 ▸ ok_b8
  have hw8 := after_eq run_b8 ▸ retSlotCalls.2.2.2.1
  refine pushStep h fr2 cl2 pt2 (local_claimArg h hv) bx2 e14 (col := 1) (by native_decide)
    (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hm8 hw8 hr8 e15 hpush (by rw [hpc2]; rfl)
    fun st3 st4 mm8 hpc4 fr4 res4 cs4 keep4 hs4 hk4 ↦ ?_
  have ht4 := tstate_keep h (tstate_keep h hi.ts hk hs (fun _ hq ↦ .inl hq)) hk4 hs4 (fun _ hq ↦ hq)
  obtain ⟨hm9, he9, hr9⟩ := after_eq run_b9 ▸ ok_b9
  refine blk h fr4 (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hm9 (by rw [he9]; simp)
    (by rw [hpc4]; rfl) fun st5 fr5 mm9 _ hc ↦ ?_
  have hd : st5.data.dmem = st4.data.dmem := mm9.dmem_eq (wfF h fr4) he9
  obtain ⟨hT, hF⟩ := NativeRustcVmX64.Arrays.pc_cond hc
  by_cases hf : (cs.push (claim0 s L pub)).size < claimCap
  · simp only [hf, ↓reduceIte] at res4
    refine third hp h hpush (st := st5) (by rw [hF (by rw [testAl, res4.1]; native_decide)]; rfl) fr5 ?_ ?_ ?_ ?_ (by rwa [hd])
    · exact (mm9.regs _ _ (hr9 (.rbx, .reg .rbx) (by simp))).trans
        ((cs4 .rbx rfl).trans ((mm8.regs _ _ (hr8 (.rbx, .reg .rbx) (by simp [pushRegs]))).trans bx2))
    · exact (mm9.regs _ _ (hr9 (.r14, .reg .r14) (by simp))).trans
        ((cs4 .r14 rfl).trans ((mm8.regs _ _ (hr8 (.r14, .reg .r14) (by simp [pushRegs]))).trans e14))
    · rw [hd]; exact pt2.keep fun j hj hj' ↦ keep4 j (by omega) hj'
    · rw [hd]; exact res4.2
  · simp only [hf, ↓reduceIte] at res4
    have hpc5 : st5.pc = Host.addrOf (k + b12Offset) :=
      (hT (by rw [testAl, res4]; native_decide)).trans (hp.label label_3_at)
    obtain ⟨hm12, he12, hr12⟩ := after_eq run_b12 ▸ ok_b12
    refine blk h fr5 (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hm12 (by rw [he12]; simp)
      hpc5 fun st6 fr6 mm12 _ hpc6 ↦ ?_
    have hd' : st6.data.dmem = st5.data.dmem := mm12.dmem_eq (wfF h fr5) he12
    refine failed hp h (st := st6) hpc6 fr6 (mm12.regs _ _ (hr12 (.r12, .lit 0) (by simp))) ?_
      (by rwa [hd', hd])
    simp only [Array.size_push] at hf; omega

/-- The first evaluation copies the squeezed challenge into the point before appending claims. -/
theorem first (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0) (hmle : MleSpec) (hpush : PushSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hi : LimbAt a s L cs 3 m0 st.data) : Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  obtain ⟨hm, h0, hr, hw, hsizes⟩ := after_eq run_b4 ▸ ok_b4
  have hw' : WrW _ (mleWords 0) := fun p hp ↦ hw p (List.mem_append_left _ hp)
  refine mleStep h hi.fr hi.r15 hi.ch (i := 0) (by native_decide) (b4_in_code.trans hp.1 (by simp [b4]))
    run_b4 hm h0 (fun p hp ↦ hr p (List.mem_cons_of_mem _ hp)) hw'
    (fun w hw ↦ (hsizes w hw).imp id (fun z ↦ by omega)) hmle hpc
    fun st1 st2 mm hpc2 fr2 hv hc2 hcs hkeep hs hk ↦ ?_
  have wf := wfPub h hi.fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec)
  have ⟨hc0, hc1, hc2'⟩ := (NativeRustcVm.Transcript.ewAt_iff.mp hi.ch)
  have pt1 : PtW m0 st1.data.dmem (chOf s) 0 := by
    intro i hl hu
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hj
    · have h0 := wordW (m0 := m0) mm (o := 112) (by native_decide) (hw (112, .load 0 64 8) (by simp))
      change NativeRustcVm.WordAt _ (off (fb m0) 112) (chOf s).c0
      simpa only [NativeRustcVmX64.Arrays.eval_load, load_frame_word hc0] using h0
    · have h1 := wordW (m0 := m0) mm (o := 120) (by native_decide) (hw (120, .load 0 72 8) (by simp))
      rw [off_off] at hc1
      change NativeRustcVm.WordAt _ (off (fb m0) 120) (chOf s).c1
      simpa only [NativeRustcVmX64.Arrays.eval_load, load_frame_word hc1] using h1
    · have h2 := wordW (m0 := m0) mm (o := 128) (by native_decide) (hw (128, .load 0 80 8) (by simp))
      rw [off_off] at hc2'
      change NativeRustcVm.WordAt _ (off (fb m0) 128) (chOf s).c2
      simpa only [NativeRustcVmX64.Arrays.eval_load, load_frame_word hc2'] using h2
    · exact hi.pt.keep (fun j hj hj' ↦ word_block_keep wf mm (writesIn_of_mid hm) (by unfold F; omega)
        fun w hw ↦ .inl (by rcases hsizes w hw with h | h <;> omega)) i hj hu
  have pt2 := pt1.keep hkeep
  have bx2 := (hcs .rbx rfl).trans ((mm.regs _ _ (hr (.rbx, .reg .rbx) (by simp [mleRegs]))).trans hi.rbx)
  have e14 := (hcs .r14 rfl).trans ((mm.regs _ _ (hr (.r14, .reg .r14) (by simp [mleRegs]))).trans hi.r14)
  have e15 := (hcs .r15 rfl).trans ((mm.regs _ _ (hr (.r15, .reg .r15) (by simp))).trans hi.r15)
  have e13 : reg st2.data .r13 = off (fb m0) 88 :=
    (hcs .r13 rfl).trans ((mm.regs _ _ (hr (.r13, .ptr 0 88) (by simp [mleRegs]))).trans (eval_ptr0 88))
  have cl2 := claims_keep h hs (fun _ hq ↦ hq) hi.claims
  obtain ⟨hm5, _, hr5⟩ := after_eq run_b5 ▸ ok_b5
  have hw5 := after_eq run_b5 ▸ retSlotCalls.2.2.1
  refine pushStep h fr2 cl2 pt2 (local_claimArg h hv) bx2 e14 (col := 0) (by native_decide)
    (b5_in_code.trans hp.1 (by simp [b5])) run_b5 hm5 hw5
    (fun p hp ↦ hr5 p (List.mem_cons_of_mem _ hp)) e13 hpush (by rw [hpc2]; rfl)
    fun st3 st4 mm5 hpc4 fr4 res4 cs4 keep4 hs4 hk4 ↦ ?_
  have ht4 := tstate_keep h (tstate_keep h hi.ts hk hs (fun _ hq ↦ .inl hq)) hk4 hs4 (fun _ hq ↦ hq)
  obtain ⟨hm6, he6, hr6⟩ := after_eq run_b6 ▸ ok_b6
  refine blk h fr4 (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hm6 (by rw [he6]; simp)
    (by rw [hpc4]; rfl) fun st5 fr5 mm6 _ hc ↦ ?_
  have hd : st5.data.dmem = st4.data.dmem := mm6.dmem_eq (wfF h fr4) he6
  obtain ⟨hT, hF⟩ := NativeRustcVmX64.Arrays.pc_cond hc
  by_cases hf : cs.size < claimCap
  · simp only [hf, ↓reduceIte] at res4
    refine second hp h hmle hpush (st := st5) (by rw [hF (by rw [testAl, res4.1]; native_decide)]; rfl)
      ⟨fr5, ?_, ?_, ?_, ?_, ?_, ?_, by rwa [hd]⟩
    · exact (mm6.regs _ _ (hr6 (.rbx, .reg .rbx) (by simp))).trans
        ((cs4 .rbx rfl).trans ((mm5.regs _ _ (hr5 (.rbx, .reg .rbx) (by simp [pushRegs]))).trans bx2))
    · exact (mm6.regs _ _ (hr6 (.r14, .reg .r14) (by simp))).trans
        ((cs4 .r14 rfl).trans ((mm5.regs _ _ (hr5 (.r14, .reg .r14) (by simp [pushRegs]))).trans e14))
    · exact (mm6.regs _ _ (hr6 (.r15, .reg .r15) (by simp))).trans
        ((cs4 .r15 rfl).trans ((mm5.regs _ _ (hr5 (.r15, .reg .r15) (by simp [pushRegs]))).trans e15))
    · rw [hd]
      refine NativeRustcVm.Layout.EWAt.of_same hc2 (n := 24) (fun j hj ↦ ?_) (by native_decide)
      rw [off_add]; exact keep4 _ (by omega) (by omega)
    · rw [hd]; exact pt2.keep fun j hj hj' ↦ keep4 j (by omega) hj'
    · rw [hd]; exact res4.2
  · simp only [hf, ↓reduceIte] at res4
    refine failed hp h (st := st5) ((hT (by rw [testAl, res4]; native_decide)).trans (hp.label label_5_at)) fr5 ?_
      (by omega) (by rwa [hd])
    exact (mm6.regs _ _ (hr6 (.r12, .reg .r12) (by simp))).trans
      ((cs4 .r12 rfl).trans (mm5.regs _ _ (hr5 (.r12, .lit 0) (by simp))))

end

end NativeRustcVmX64.Tables.PublicInputPhase
