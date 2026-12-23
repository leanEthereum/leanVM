module

public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NovelEval.Names
public import NativeRustcVmArm.Whir.NovelEval.Sum
public import NativeRustcVmArm.Whir.NovelEval.Outer

/-! The exact NovelEval frame, malformed-count exit, and tagged cubic result. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NovelEval NativeVm.Model
open NativeRustcVm.Whir NativeRustcArm
open NativeRustcVm.Transcript (off OptEWAt)

public section

/-- The sum `Done` holds is `novelEval`. -/
theorem novelEval_done (m0 : MachineData) :
    NativeVm.Model.novelEval (slice m0 m0.regs.X1 m0.regs.X2) (wordSlice m0 m0.regs.X3.toBitVec m0.regs.X4.toNat) =
      novelAcc (csOf m0) (basisOf m0 (wn m0)) (lenOf m0) := by
  show NativeVm.Model.novelEval (csOf m0) (whatOf m0) = _
  rw [novelEval_eq, csOf_size, whatOf_size]
  rfl

variable [Host] {k : Nat}

/-- The output region and the frame, for the tagged output. -/
theorem out_env {m0 st : MachineData} (hpre : NovelEvalPre m0) (hfr : NFrame m0 st)
    (h19 : st.regs.X19 = m0.regs.X0) :
    (Env.ofMachine st [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]).WF ∧
      Match (Env.ofMachine st [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]) outS st := by
  obtain ⟨hS, -, -, hout⟩ := hpre
  have hF : 432 ≤ novelEvalStack := by native_decide
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS hF
  refine ⟨Env.wf_of ⟨⟨(hfr.readable ⟨hfmap, hfnw⟩).1, hfnw⟩, ⟨(hfr.readable hout.1).1, hout.1.2⟩,
      trivial⟩ (List.pairwise_pair.mpr (apart_frame hout.2 hF hS.2.1).symm), ?_⟩
  exact match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval, fbOf])
    ⟨by
      show st.regs.X19.toBitVec = m0.regs.X0.toBitVec + BitVec.ofInt 64 0
      rw [h19]; simp, trivial⟩ trivial trivial trivial

/-- What the epilogue keeps: memory outside the output and the stack. -/
theorem out_same {m0 st st' : MachineData} {S : SState} (hpre : NovelEvalPre m0)
    (hfr : NFrame m0 st)
    (hwf : (Env.ofMachine st [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]).WF)
    (hm : Match (Env.ofMachine st [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]) S st')
    (hS : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 32) :
    ChangesIn m0 st' novelEvalStack [⟨m0.regs.X0.toBitVec, 32⟩] := by
  intro a ha
  rw [hm.get?_mem0 hwf fun hw ↦ ha (.inl ⟨_, List.mem_singleton_self _,
    Written.inRange (r := 1) rfl hpre.2.2.2.1.2 hS hw⟩)]
  exact hfr.same a fun h ↦ ha (h.elim (fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) .inr)

/-- Write the three limbs, the success tag, and restore the caller's registers. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : NovelEvalPre m0)
    (hc : cnt m0 ≤ 32) {st : MachineData} (hD : Done m0 st) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ NovelEvalPost m0 s.data)
      ⟨st, Host.addrOf (k + b19Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := out_env hpre hD.fr hD.x19
  have hk19 := b19_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk19 run_b19 hwf hm fun s1 hm1 hpc1 ↦ ?_
  have hk20 := b20_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc1' : s1.pc = Host.addrOf (k + b20Offset) := hpc1
  refine exec_at hk20 (exec_after run_b19 run_b20_some) hwf hpc1' hm1 fun s2 hm2 hpc2 ↦ .done _ ?_
  have hb := after_eq run_b20_some ▸ b20_some_restores
  obtain ⟨hsaved, hx30⟩ := hD.fr.ret hm2 hwf x30_mem hb.1
  have hb1 : (Env.ofMachine st [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]).regions[1]? =
      some (m0.regs.X0.toBitVec, 32) := rfl
  refine ⟨hpc2.trans (by simp only [retOf, hx30]), ?_, out_same hpre hD.fr hwf hm2 hb.2, hsaved⟩
  show OptEWAt _ _ (if m0.regs.X2.toNat ≤ foldedCap then _ else _)
  simp only [show m0.regs.X2.toNat ≤ foldedCap from hc, ↓reduceIte]
  rw [novelEval_done]
  refine ⟨?_, ?_⟩
  · have h := Match.wordAt_write hm2 hb1 (o := 0) (by native_decide) (v := .lit 1) (by native_decide)
    rwa [NativeRustcVm.addr_add_zero] at h
  · rw [NativeRustcVm.ewAt_iff]
    have w0 := Match.wordAt_write hm2 hb1 (o := 8) (by native_decide) (v := .reg .X24) (by native_decide)
    have w1 := Match.wordAt_write hm2 hb1 (o := 16) (by native_decide) (v := .reg .X27) (by native_decide)
    have w2 := Match.wordAt_write hm2 hb1 (o := 24) (by native_decide) (v := .reg .X25) (by native_decide)
    change NativeRustcVm.WordAt _ _ st.regs.X24 at w0
    change NativeRustcVm.WordAt _ _ st.regs.X27 at w1
    change NativeRustcVm.WordAt _ _ st.regs.X25 at w2
    rw [hD.x24] at w0; rw [hD.x27] at w1; rw [hD.x25] at w2
    simpa only [off, addr_add] using And.intro w0 (And.intro w1 w2)

private theorem finish_none (hp : Placed code k) {m0 : MachineData} (hpre : NovelEvalPre m0)
    (hc : 32 < cnt m0) {st : MachineState} (hfr : NFrame m0 st.data)
    (h19 : st.data.regs.X19 = m0.regs.X0) (hpc : st.pc = Host.addrOf (k + b9Offset)) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ NovelEvalPost m0 s.data) st := by
  have hk9 := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk9 run_b9 (Env.wf_nil _) hpc (match_nil _) fun s1 hm1 hpc1 ↦ ?_
  have hb9 := after_eq run_b9 ▸ b9_keeps
  have hfr1 := hfr.of_regs (match_nil _) hm1 (Env.wf_nil _) rfl hb9.1 hb9.2
  have h19' : s1.data.regs.X19 = m0.regs.X0 :=
    (Match.reg_eq (r := .X19) (match_nil _) hm1 rfl rfl).trans h19
  have h8 : s1.data.regs.X8 = 0 := UInt64.toBitVec_inj.mp (hm1.regs .X8 _ rfl)
  simp only [PcOk] at hpc1
  rw [hp.label (j := b20Offset) label_14_at] at hpc1
  obtain ⟨hwf, hm⟩ := out_env hpre hfr1 h19'
  have hk20 := b20_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk20 run_b20 hwf hpc1 hm fun s2 hm2 hpc2 ↦ .done _ ?_
  have hb := after_eq run_b20 ▸ b20_restores
  obtain ⟨hsaved, hx30⟩ := hfr1.ret hm2 hwf x30_mem hb.1
  refine ⟨hpc2.trans (by simp only [retOf, hx30]), ?_, out_same hpre hfr1 hwf hm2 hb.2, hsaved⟩
  show OptEWAt _ _ (if m0.regs.X2.toNat ≤ foldedCap then _ else _)
  have h : ¬m0.regs.X2.toNat ≤ foldedCap := Nat.not_le.mpr hc
  simp only [h, ↓reduceIte]
  have hb1 : (Env.ofMachine s1.data [(fbOf m0, 432), (m0.regs.X0.toBitVec, 32)]).regions[1]? =
      some (m0.regs.X0.toBitVec, 32) := rfl
  have hw := Match.wordAt_write hm2 hb1 (o := 0) (by native_decide) (v := .reg .X8) (by native_decide)
  change NativeRustcVm.WordAt _ _ s1.data.regs.X8 at hw
  rwa [h8, NativeRustcVm.addr_add_zero] at hw

private theorem from_mid (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {m0 : MachineData} (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32) {st : MachineState}
    (hM : BasisExit k m0 st) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ NovelEvalPost m0 s.data) st := by
  refine (mid_sum hp hM).bind fun s h ↦ ?_
  rcases h with ⟨hD, hpc⟩ | ⟨hI, hpc, hlt⟩
  · obtain ⟨d, pc⟩ := s
    simp only at hpc
    subst pc
    exact finish hp hpre hc hD
  · have hloop := Sym.loop (tr := step1 Host.exe)
      (Q := fun s ↦ Done m0 s.data ∧ s.pc = Host.addrOf (k + b19Offset))
      (fun n s ↦ ∃ t, n = lenOf m0 - t ∧ t < lenOf m0 ∧ s.pc = Host.addrOf (k + b13Offset) ∧
        SInv m0 t s.data)
      (fun n s ⟨t, hn, ht, hpc, hI⟩ ↦ by
        obtain ⟨d, pc⟩ := s
        simp only at hpc
        subst pc
        refine (sum_step hp hkmul hpre hc ht hI).mono fun s' h ↦ ?_
        rcases h with h | ⟨hI', hpc', hlt'⟩
        · exact .inl h
        · exact .inr ⟨lenOf m0 - (t + 1), by omega, t + 1, rfl, hlt', hpc', hI'⟩)
      (n := lenOf m0) ⟨0, by omega, hlt, hpc, hI⟩
    refine hloop.bind fun ⟨d, pc⟩ ⟨hD, hpc⟩ ↦ ?_
    simp only at hpc
    subst pc
    exact finish hp hpre hc hD

/-- **`novel_eval`'s contract.** -/
theorem novelEval_spec (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmemset : Spec (label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost) :
    Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost := by
  intro m0 hpre
  have hpre' := hpre
  obtain ⟨hS, hcs, hwin, hout⟩ := hpre'
  have hF : 432 ≤ novelEvalStack := by native_decide
  obtain ⟨hfmap, hfnw, hfe⟩ := frame_ok hS hF
  rw [show Labels.label NativeRustcVmArm.Vm.NovelEval.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.NovelEval.b0Offset) from hp.label NativeRustcVmArm.Vm.NovelEval.entry_at]
  have hk0 : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.NovelEval.b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  let fb := fbOf m0
  let env0 := Env.ofMachine m0 [(fb, 432)]
  have hwf0 : env0.WF := wf_one hfmap hfnw
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, trivial⟩
      (by simp [Sym.eval, fb, fbOf]) trivial trivial trivial trivial
  refine exec_then hk0 run_b0 hwf0 hm0 fun s1 hm1 hpc1 ↦ ?_
  have hb0 := after_eq run_b0 ▸ b0_frame
  have hfr1 : NFrame m0 s1.data := Frame.of_entry hS hF hwf0 hm1 rfl hb0.1 hb0.2.2 hb0.2.1
  -- `memset` of the basis
  have hx0 : s1.data.regs.X0.toBitVec = fb + BitVec.ofNat 64 88 := (hm1.regs .X0 _ rfl).trans rfl
  have hx2 : s1.data.regs.X2.toNat = 248 := by
    show (s1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ rfl]
    rfl
  have hpre1 : MemsetPre s1.data := by
    unfold MemsetPre
    rw [hx0, hx2]
    exact hfr1.readable (Readable.sub ⟨hfmap, hfnw⟩ (by omega))
  refine call_then hpc1 hmemset hpre1 fun s2 hpc2 ⟨_, _, hsame2, hsv2⟩ ↦ ?_
  rw [hx0, hx2] at hsame2
  have hfr2 := hfr1.change hsame2 (fun p h ↦ .inr (inRange_frame_sub hS hF (by omega) h))
    (fun q hq j hj ↦ not_inRange_slot hS hF (by omega) (slots_le q hq) hj
      (.inl (by have := slots_ge q hq; omega)))
    (fun r hr _ ↦ hsv2.1 r hr) hsv2.2.1 hsv2.2.2
  have e2 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23], s2.data.regs.getXReg r =
      s1.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hsv2.1 _ rfl
  have f19 : s2.data.regs.getXReg .X19 = m0.regs.getXReg .X0 :=
    (e2 .X19 (by simp)).trans (UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl))
  have f20 : s2.data.regs.getXReg .X20 = m0.regs.getXReg .X1 :=
    (e2 .X20 (by simp)).trans (UInt64.toBitVec_inj.mp (hm1.regs .X20 _ rfl))
  have f21 : s2.data.regs.getXReg .X21 = m0.regs.getXReg .X2 :=
    (e2 .X21 (by simp)).trans (UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl))
  have f22 : s2.data.regs.getXReg .X22 = m0.regs.getXReg .X3 :=
    (e2 .X22 (by simp)).trans (UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl))
  have f23 : s2.data.regs.getXReg .X23 = m0.regs.getXReg .X4 :=
    (e2 .X23 (by simp)).trans (UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl))
  have h21 : (s2.data.regs.getXReg .X21).toBitVec.toNat = cnt m0 := by
    rw [f21]
    rfl
  have hk1 := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc2' : s2.pc = Host.addrOf (k + b1Offset) := hpc2
  refine exec_at hk1 run_b1 (Env.wf_nil _) hpc2' (match_nil _) fun s3 hm3 hpc3 ↦ ?_
  have hb1 := after_eq run_b1 ▸ b1_keeps
  have hfr3 := hfr2.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hb1.1 hb1.2
  have e3 : ∀ r, s3.data.regs.getXReg r = s2.data.regs.getXReg r := fun r ↦
    Match.reg_eq (match_nil _) hm3 (r := r) (v := .reg r) (by cases r <;> rfl) (by cases r <;> rfl)
  have hfit : BasisFit m0 s3.data BasisView.entry := BasisFit.start
    ((e3 .X19).trans f19) ((e3 .X20).trans f20) ((e3 .X21).trans f21)
    ((e3 .X22).trans f22) ((e3 .X23).trans f23)
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  simp only [Env.ofMachine_regs, bv_ult_toNat, bv_beq_toNat, h21, BitVec.toNat_ofNat] at hpc3
  by_cases hc : 32 < cnt m0
  · simp only [show ¬cnt m0 < 32 % 2 ^ 64 by omega, show cnt m0 ≠ 32 % 2 ^ 64 by omega,
      decide_false, Bool.not_false, Bool.and_self, ↓reduceIte] at hpc3
    rw [hp.label (j := b9Offset) label_7_at] at hpc3
    exact finish_none hp hpre hc hfr3 ((e3 .X19).trans f19) hpc3
  · have hdec : (!decide (cnt m0 < 32 % 2 ^ 64) && !decide (cnt m0 = 32 % 2 ^ 64)) = false := by
      rw [show 32 % 2 ^ 64 = 32 from rfl]
      by_cases h : cnt m0 < 32
      · simp [h]
      · simp [show cnt m0 = 32 by omega]
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact (build_basis hp hkmul hpre (by omega) hfr3 hfit hpc3).bind fun _ hb ↦
      from_mid hp hkmul hpre (by omega) hb

end

end NativeRustcVmArm.Whir.NovelEval
