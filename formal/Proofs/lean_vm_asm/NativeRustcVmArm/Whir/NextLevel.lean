module

public import Bridge.NativeRustcVmArm.Code.Vm.SampleQueries.Names
public import NativeRustcVmArm.Whir.NextLevel.Mid
public import NativeRustcVmArm.Whir.NextLevel.Glue
public import NativeVm.Math.Whir.Roots

/-! `next_level` reads the commitment, samples a point, reads the scalar, grinds the query
nonce, samples indices into the new glue slot, and consumes their openings. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Ring NativeRustcVmArm.Vm.NextLevel LeanVM.Parameters
open NativeRustcVm (EWAt BufEWAt BufWordsAt)
open NativeRustcVmArm.Arrays (pc_cond)

public section

variable [Host] {k : Nat}

section
variable {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW} {m0 : MachineData}

/-- Sample the indices directly into the fresh glued slot, leaving the point and scalar intact. -/
theorem sample (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hsq : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    {st : MachineState} {point : Array EW} {v : EW} {s4 : TState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hs : AtPoint a w m0 st.data point s4)
    (hv : EWAt st.data.dmem (loc m0 0) v) (hr : runN level w m0 s = (queryM m0 level w point v).run s4)
    (cont : ∀ st qs s5, st.pc = Host.addrOf (k + b11Offset) → AtPoint a w m0 st.data point s5 →
      EWAt st.data.dmem (loc m0 0) v → BufWordsAt st.data.dmem (off (gA m0 w) 760) queryCap qs.toList →
      runN level w m0 s = tailSample m0 point v qs w s5 →
      Eventually (step1 Host.exe) (Goal a s level w m0) st) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have d := input h
  have c := ctx h
  have hle : 272 + sampleQueriesStack ≤ nextLevelStack := by native_decide
  refine blk hp h b9_in_code (by simp [b9]) run_b9 (wfF h hs.frame) (mF h hs.frame)
    (by native_decide) rfl (by native_decide) hs.frame hpc fun st9 hm9 hpc9 hf9 _ ↦ ?_
  have hd9 : st9.data.dmem = st.data.dmem := hm9.dmem_eq (wfF h hs.frame) rfl
  have eq9 (r : XReg) (hr : calleeSaved r = true) : st9.data.regs.getXReg r = st.data.regs.getXReg r := by
    cases r <;> first | contradiction | exact Match.reg_eq (mF h hs.frame) hm9 rfl rfl
  have hx0 : st9.data.regs.X0.toBitVec = tA m0 :=
    (hm9.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hs.regs.x22)
  have hx1 : st9.data.regs.X1.toNat = depth m0 level := by
    have e := hm9.regs .X1 _ rfl
    sym_simp at e
    simp only [Env.ofMachine_regs] at e
    change (st9.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [e, BitVec.toNat_add, show st.data.regs.getXReg .X24 = _ from hs.regs.x24,
      show st.data.regs.getXReg .X25 = _ from hs.regs.x25, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, ← d.rate]
    have hm : mu m0 ≤ 30 := d.residual
    have ht := d.rate64
    exact Nat.mod_eq_of_lt (by change mu m0 + level.logInvRate < _; omega)
  have hx2 : st9.data.regs.X2.toNat = level.queries :=
    (congrArg BitVec.toNat ((hm9.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hs.regs.x23))).trans d.queries.symm
  have hx3 : st9.data.regs.X3.toBitVec = off (gA m0 w) 760 := by
    have e := hm9.regs .X3 _ rfl
    sym_simp at e
    exact e.trans (congrArg (· + 760#64) hs.slot)
  have hout : WhirOut st9.data (tA m0) a (off (gA m0 w) 760) queryBufBytes sampleQueriesStack :=
    whirOut' h hf9 hle (whirOut_sub (g_out h) (by native_decide))
  simp only [b9_length, b9Length] at hpc9
  refine ncall c hf9 hle (o := 0) (n := 0) (by native_decide) (hsq a s4) hpc9 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ ?_, hq.2.2.2⟩)
    fun m10 hf10 hq hsame hcs ↦ ?_
  · exact ⟨hx0.symm ▸ whirT' h hf9 hle, hx0.symm ▸ hd9.symm ▸ hs.ts,
      hx2.symm ▸ d.queriesCap, hx0.symm ▸ hx3.symm ▸ hout⟩
  · simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
      NativeRustcVm.Region.Holds] at hq'
    rcases hq' with (ho | ht) | hst
    · rw [hx3] at ho
      exact .inr (.inr (.inr (g_in h (NativeRustcVm.InRange.of_sub ho (g_out h).1.2.1 (by native_decide)))))
    · exact .inr (.inr (.inl (hx0 ▸ ht)))
    · exact .inl hst
  · obtain ⟨h0, ⟨qs, s5, hres, hqs, hts⟩, hchange, -⟩ := hq
    rw [hx1, hx2] at hres
    rw [hx3] at hqs
    rw [hx0] at hts
    have hv10 : EWAt m10.dmem (loc m0 0) v :=
      keepC c hf9 hle (by native_decide) hsame (by rw [NativeRustcVm.length_ewBytes]; native_decide)
        (Or.inr (by native_decide)) (hd9.symm ▸ hv)
    have prefix_le := slot_bound h
    have hw10 := state_keep h hchange (hd9.symm ▸ hs.state) fun q hq hpre ↦ by
      have hpW : (pA m0).toNat + whirBytes ≤ 2 ^ 64 := d.output.1.2.1
      have hpP : (pA m0).toNat + (760 + 2576 * w.glued.size) ≤ 2 ^ 64 := by omega
      have hwp := NativeRustcVm.InRange.mono hpre hpP hpW (by rfl) (by omega)
      simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds] at hq
      rcases hq with hq | hq
      · rcases hq with hq | hq
        · exact NativeRustcVm.InRange.of_sub (hx3 ▸ hq) (g_out h).1.2.1 (by native_decide)
        · exact (workspace_not_t h hwp (hx0 ▸ hq)).elim
      · exact (workspace_not_callee h hf9 hle hwp hq).elim
    have hp10 : BufEWAt m10.dmem (off (gA m0 w) 32) stackCap point.toList := by
      refine bufEWAt_of_agree (n := 728) ?_ (by native_decide) (hd9.symm ▸ hs.point)
      intro i hi _
      refine hchange _ fun hq ↦ ?_
      have hn : (off (gA m0 w) 32).toNat + 728 ≤ 2 ^ 64 := NativeRustcVm.NoWrap.sub (g_out h).1.2.1 (by native_decide)
      have hii := NativeRustcVm.inRange_add (a := off (gA m0 w) 32) hi (by native_decide)
      have hwp := g_in h (NativeRustcVm.InRange.of_sub hii (g_out h).1.2.1 (by decide : 32 + 728 ≤ 2576))
      simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds] at hq
      rcases hq with hq | hq
      · rcases hq with hq | hq
        · have hap : Apart (off (gA m0 w) 32) 728 (off (gA m0 w) 760) queryBufBytes := by
            left
            have hg : (gA m0 w).toNat + 2576 ≤ 2 ^ 64 := (g_out h).1.2.1
            change (gA m0 w + BitVec.ofNat 64 32).toNat + 728 ≤ (gA m0 w + BitVec.ofNat 64 760).toNat
            rw [NativeRustcVm.toNat_add_ofNat (a := gA m0 w) (i := 32) (by omega),
              NativeRustcVm.toNat_add_ofNat (a := gA m0 w) (i := 760) (by omega)]
          rw [hx3] at hq
          exact NativeRustcVm.Apart.not_inRange hap hn hout.1.2.1 hii hq
        · exact workspace_not_t h hwp (hx0 ▸ hq)
      · exact workspace_not_callee h hf9 hle hwp hq
    refine blk hp h b10_in_code (by simp [b10]) run_b10 (wfF h hf10) (mF h hf10)
      (by native_decide) rfl (by native_decide) hf10 rfl fun st10 hm10 hpc10 hf10' _ ↦ ?_
    have hd10 : st10.data.dmem = m10.dmem := hm10.dmem_eq (wfF h hf10) rfl
    have eq10 (r : XReg) (hr : calleeSaved r = true) : st10.data.regs.getXReg r = m10.regs.getXReg r := by
      cases r <;> first | contradiction | exact Match.reg_eq (mF h hf10) hm10 rfl rfl
    simp only [PcOk, b10_length, b10Length] at hpc10
    sym_simp at hpc10
    have hpc10 := (pc_cond hpc10).2 (by simp [Env.ofMachine_regs, show m10.regs.getXReg .X0 = 1 from h0])
    have eq (r : XReg) (hr : calleeSaved r = true) := (eq10 r hr).trans ((hcs r hr).trans (eq9 r hr))
    exact cont st10 qs s5 hpc10 ⟨hf10', hs.regs.of_cs eq, (congrArg UInt64.toBitVec (eq .X20 rfl)).trans hs.workspace,
      (congrArg UInt64.toBitVec (eq .X26 rfl)).trans hs.slot, hd10.symm ▸ hw10, hd10.symm ▸ hp10,
      hd10.symm ▸ hts, OpenOk.keep (NativeVm.Math.Whir.sampleQueries_keepsRoots _ _) hres hs.openings⟩
      (hd10.symm ▸ hv10) (hd10.symm ▸ hqs) (hr.trans (after_queries hres))

end

/-- Exact callable contract for AArch64 `next_level`. -/
theorem nextLevel_spec (hp : Placed code k)
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel) (EachRowNextPre a q rows)
      (EachRowNextPost rows))
    (hgl : ∀ s p qs, Spec (Labels.label NativeRustcVmArm.Vm.GlueLevel.entryLabel) (GlueLevelPre s p qs) (GlueLevelPost s p qs))
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsqz : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel) (QueryOpeningsPre a s Q)
      (QueryOpeningsPost a s Q))
    (hrc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel) (ReadCommitmentPre a s)
      (ReadCommitmentPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hsq : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s)
      (SampleQueriesPost a s)) :
    ∀ a s level w, Spec (Labels.label entryLabel) (NextLevelPre a s level w) (NextLevelPost a s level w) := by
  intro a s level w m0 h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label (j := entryOffset) entry_at]
  exact entry hp h hrc fun _ _ hpc hf hr harg hw ht hoo hrc' ↦
    head hp h hsc hpc hf hr harg hw ht hoo fun _ _ _ hpc' hs hsc' ↦
      scalar hp h hrs hpc' hs (after_point hrc' hsc') fun _ _ _ hpc'' hs' hv hm ↦
        grind_step hp h hgr hpc'' hs' hv hm fun _ _ hpc''' hs'' hv' hm' ↦
          sample hp h hsq hpc''' hs'' hv' hm' fun _ _ _ hpc₅ hs₅ hv₅ hqs hm₅ ↦
            suffix hp h her hgl hmc hsqz hqo hpc₅ hs₅.frame hs₅.regs.x19 hs₅.workspace hs₅.regs.x21
              hs₅.regs.x22 hs₅.slot hs₅.state hs₅.point hv₅ hqs hs₅.ts hs₅.openings hm₅

end

end NativeRustcVmArm.Whir.NextLevel
