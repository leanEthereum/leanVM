module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Calls

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region WordAt EWAt)
open NativeRustcVm.KeccakGkr (off claimBytes muOff pointOff outBytes)

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData} {k : Nat} {R : MachineState → Prop}

private abbrev mleEnv (m st : MachineData) := Env.ofMachine st [(fbA m, F), (m.regs.X4.toBitVec, claimBytes)]

private theorem match_mle (h : KeccakOpenPre a s inst first claim iw m) {st : MachineData}
    (hb : Body m st) (hw : WordAt st.dmem (loc m 136) m.regs.X4) :
    (mleEnv m st).WF ∧ Match (mleEnv m st) claimS st := by
  have hf := frameReadable h.1 hb
  have hc := external_claim h
  have hap : Apart (fbA m) F m.regs.X4.toBitVec claimBytes :=
    (Whir.apart_frame hc.apart frame_le h.1.2.1).symm
  refine ⟨Env.wf_of ⟨hf, ⟨Mapped.kept' hc.ok.1 hb.kept, hc.ok.2⟩, trivial⟩ (List.pairwise_pair.mpr hap),
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩⟩
  change (mleEnv m st).load 0 136 8 = m.regs.X4.toBitVec + 0#64
  rw [Sumcheck.load_word hw, BitVec.add_zero]

/-- The pack polynomial and the two equality factors, using the exact 24-byte return slots. -/
theorem factors (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hmle : MleSpec) (heq : EqSpec)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + entryOff)) (hb : Body m st.data)
    (data : Opening a m t p sl st.data) (hrd : Ready m gamma value st.data)
    (cont : ∀ z, z.pc = Host.addrOf (k + b41Offset) → State m st.data gamma value z.data →
      EWAt z.data.dmem (loc m 208) (multilinearEval claim.mu ((p.extract 0 inst.size).extract 0 4) *
        eqEval (claim.point.extract 0 (inst.size - 4)) ((p.extract 0 inst.size).extract 4 (p.extract 0 inst.size).size)) →
      EWAt z.data.dmem (loc m 232) (eqEval inst (p.extract 0 inst.size)) → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  have h' := h
  obtain ⟨_, _, _, _, hn, hlo, hhi, _, _, _, hmus, _, hcs, _⟩ := h'
  have hps : inst.size ≤ p.size := by rw [data.pointSize, ← hn]; omega
  have hp4 : (p.extract 0 4).size = 4 := by rw [Array.size_extract]; omega
  have hstep : (p.extract 0 inst.size).size = inst.size := by simp [Array.size_extract, min_eq_left hps]
  have htail : (p.extract 4 inst.size).size = inst.size - 4 := by simp [Array.size_extract, min_eq_left hps]
  have hclaim : (claim.point.extract 0 (inst.size - 4)).size = inst.size - 4 := by
    rw [Array.size_extract]; omega
  have htake : (p.extract 0 inst.size).extract 0 4 = p.extract 0 4 := by
    simp [Array.extract_extract, Nat.min_eq_left hlo]
  have hdrop : (p.extract 0 inst.size).extract 4 (p.extract 0 inst.size).size = p.extract 4 inst.size := by
    simp [Array.extract_extract, hstep]
  obtain ⟨hml, hma, hcp⟩ := claim_words h hb
  have cgeom := external_claim h
  have ogeom := external_out h
  have mu : Source m st.data (off m.regs.X4.toBitVec (muOff + 8)) claim.mu :=
    ⟨cgeom.sub (by rw [hmus]; native_decide), hma⟩
  have lead : Source m st.data (off (oA m) 8) (p.extract 0 4) := by
    refine ⟨ogeom.sub (by rw [hp4]; native_decide), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract data.out.1.2.2 0 4
  have cp : Source m st.data (off m.regs.X4.toBitVec (pointOff + 8)) (claim.point.extract 0 (inst.size - 4)) := by
    refine ⟨cgeom.sub (by rw [hclaim]; change 424 + 24 * (inst.size - 4) ≤ 1144; omega), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract hcp 0 (inst.size - 4)
  have ptail : Source m st.data (off (oA m) 104) (p.extract 4 inst.size) := by
    refine ⟨ogeom.sub (by rw [htail]; change 104 + 24 * (inst.size - 4) ≤ 2408; omega), ?_⟩
    simpa only [off, NativeRustcVm.addr_add_add] using ewsAt_extract data.out.1.2.2 4 inst.size
  have pstep : Source m st.data (off (oA m) 8) (p.extract 0 inst.size) := by
    refine ⟨ogeom.sub (by rw [hstep]; change 8 + 24 * inst.size ≤ 2408; omega), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract data.out.1.2.2 0 inst.size
  have hshort : (m.regs.X2 - 4).toNat = inst.size - 4 := by
    change (m.regs.X2 - 4).toBitVec.toNat = _
    rw [UInt64.toBitVec_sub]
    exact (NativeRustcVm.toNat_sub_ofNat (show 4 ≤ m.regs.X2.toBitVec.toNat by rw [UInt64.toNat_toBitVec, ← hn]; exact hlo)).trans (by rw [UInt64.toNat_toBitVec, ← hn])
  obtain ⟨hwf, hm⟩ := match_mle h hb hrd.w136
  refine glue hp b37_in_code (by simp [b37]) run_b37 hpc ⟨hb, hrd, fun _ _ ↦ rfl, fun _ h ↦ h⟩ hwf hm
    (by native_decide) fun c37 hm37 pc37 hs37 _ ↦ ?_
  have hml' : (mleEnv m st.data).load 1 24 8 = 16#64 := Sumcheck.load_word hml
  have hl136 : (mleEnv m st.data).load 0 136 8 = m.regs.X4.toBitVec := Sumcheck.load_word hrd.w136
  refine mle h hmle hs37 pc37 mu lead (by rw [hp4]; native_decide) (pointReg hm37 (r := .X0) (o := 304) rfl)
    (UInt64.toBitVec_inj.mp ((hm37.regs .X1 _ rfl).trans (hm37.regs .X3 _ rfl).symm))
    ?_ ?_ ((hm37.regs .X4 _ rfl).trans hrd.x25) (by rw [hp4]; exact congrArg BitVec.toNat (hm37.regs .X5 _ rfl))
    fun z38 pc38 hs38 hMle ↦ ?_
  · change (c37.data.regs.getXReg .X2).toBitVec = _
    rw [hm37.regs .X2 _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [hml', hl136]
    rfl
  · change (c37.data.regs.getXReg .X3).toBitVec.toNat = claim.mu.size
    rw [hm37.regs .X3 _ rfl, hmus]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rw [hml']
    rfl
  obtain ⟨wf38, m38⟩ := match_frame h.1 hs38.body
  refine glue hp b38_in_code (by simp [b38]) run_b38 (pc38.trans (by rw [Nat.add_assoc]; rfl)) hs38 wf38 m38
    (by native_decide) fun c38 hm38 pc39 hs38' hd38 ↦ ?_
  refine eval₂ (o := 176) h (by decide : F + eqEvalStack ≤ N) heq hs38' pc39 cp ptail
    (by native_decide) (by native_decide) (pointReg hm38 (r := .X0) rfl) ?_ ?_ ?_ ?_
    fun z39 pc39' hs39 hpack hkeep39 ↦ ?_
  · exact congrArg UInt64.toBitVec (loaded hm38 (r := .X1) (o := 32) rfl hs38.ready.w32)
  · change (c38.data.regs.getXReg .X2).toNat = _
    rw [loaded hm38 (r := .X2) (o := 40) rfl hs38.ready.w40, hshort, hclaim]
  · change (c38.data.regs.getXReg .X3).toBitVec = _
    rw [hm38.regs .X3 _ rfl]
    simp only [Sym.eval, BinOp.apply, ext_W64, low_W64, Env.ofMachine_regs]
    exact congrArg (· + 104#64) hs38.ready.x23
  · change (c38.data.regs.getXReg .X4).toNat = _
    rw [loaded hm38 (r := .X4) (o := 40) rfl hs38.ready.w40, hshort, htail]
  have hmle39 : EWAt z39.data.dmem (loc m 304) (multilinearEval claim.mu (p.extract 0 4)) := by
    refine Clobber.keepLocal hs38'.body hkeep39 (by native_decide) (by native_decide) ?_ (.inr (by native_decide)) h.1 ?_
    · rw [NativeRustcVm.length_ewBytes]; native_decide
    · rw [hd38]; exact hMle
  obtain ⟨wf39, m39⟩ := match_frame h.1 hs39.body
  refine glue hp b39_in_code (by simp [b39]) run_b39 (pc39'.trans (by rw [Nat.add_assoc]; rfl)) hs39 wf39 m39
    (by native_decide) fun c39 hm39 pc40 hs39' hd39 ↦ ?_
  refine mul h hmul hs39' pc40 (o := 208) (p := 304) (q := 176) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (pointReg hm39 (r := .X0) rfl) (pointReg hm39 (r := .X1) rfl) (pointReg hm39 (r := .X2) rfl)
    (by rw [hd39]; exact hmle39)
    (by rw [hd39]; exact hpack) fun z40 pc40' hs40 hin _ ↦ ?_
  obtain ⟨wf40, m40⟩ := match_frame h.1 hs40.body
  refine glue hp b40_in_code (by simp [b40]) run_b40 (pc40'.trans (by rw [Nat.add_assoc]; rfl)) hs40 wf40 m40
    (by native_decide) fun c40 hm40 pc41 hs40' hd40 ↦ ?_
  refine eval₂ (o := 232) h (by decide : F + eqEvalStack ≤ N) heq hs40' pc41 (instance_source h hb) pstep
    (by native_decide) (by native_decide) (pointReg hm40 (r := .X0) rfl) ?_ ?_ ((hm40.regs .X3 _ rfl).trans hs40.ready.x25) ?_
    fun z41 pc41' hs41 hon hkeep41 ↦ ?_
  · exact congrArg UInt64.toBitVec (loaded hm40 (r := .X1) (o := 128) rfl hs40.ready.w128)
  · change (c40.data.regs.getXReg .X2).toNat = _
    rw [loaded hm40 (r := .X2) (o := 24) rfl hs40.ready.w24, ← hn]
  · change (c40.data.regs.getXReg .X4).toNat = _
    rw [loaded hm40 (r := .X4) (o := 24) rfl hs40.ready.w24, ← hn, hstep]
  refine cont z41 (pc41'.trans (by rw [Nat.add_assoc]; rfl)) hs41 ?_ hon
  rw [htake, hdrop]
  refine Clobber.keepLocal hs40'.body hkeep41 (by native_decide) (by native_decide) ?_ (.inl ?_) h.1 ?_
  · rw [NativeRustcVm.length_ewBytes]; native_decide
  · rw [NativeRustcVm.length_ewBytes]
  · rw [hd40]; exact hin

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
