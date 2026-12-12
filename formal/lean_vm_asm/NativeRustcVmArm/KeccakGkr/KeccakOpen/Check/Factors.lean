module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Calls

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region WordAt)
open NativeRustcVm.KeccakGkr (off claimBytes)

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData} {k : Nat} {R : MachineState → Prop}

private abbrev mleEnv (m0 m : MachineData) :=
  Env.ofMachine m [(fbA m0, 272), (m0.regs.X4.toBitVec, 768)]

private theorem match_mle (h : KeccakOpenPre a s inst first claim iw m0) {m : MachineData}
    (hb : Body m0 m) (hw : WordAt m.dmem (loc m0 144) m0.regs.X4) :
    (mleEnv m0 m).WF ∧ Match (mleEnv m0 m) (claimS 144) m := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  have hc := external_claim h
  have hstack := noWrap_stackBelow h.1
  have he : off (stackBelow m0 keccakOpenStack) (keccakOpenStack - 272) = fbA m0 := by
    change m0.regs.SP.toBitVec - BitVec.ofNat 64 keccakOpenStack +
      BitVec.ofNat 64 (keccakOpenStack - 272) = m0.regs.SP.toBitVec - 272#64
    have hl := frame_le
    have eq := BitVec.ofNat_add 272 (keccakOpenStack - 272) (n := 64)
    rw [show 272 + (keccakOpenStack - 272) = keccakOpenStack by omega] at eq
    rw [eq]
    bv_omega
  have hap : Apart (fbA m0) 272 m0.regs.X4.toBitVec 768 := by
    have hp := KeccakGkr.Apart.sub hc.apart.symm hstack hc.ok.2
      (o := keccakOpenStack - 272) (n := 272) (o' := 0) (n' := 768)
      (by have := frame_le; omega) (by decide : 0 + 768 ≤ 768) (by decide) (by decide)
    change Apart (off (stackBelow m0 keccakOpenStack) (keccakOpenStack - 272)) 272
      (m0.regs.X4.toBitVec + 0#64) 768 at hp
    rwa [he, NativeRustcVm.addr_add_zero] at hp
  refine ⟨Env.wf_of ⟨⟨Mapped.kept' hm hb.kept, hn⟩, ⟨Mapped.kept' hc.ok.1 hb.kept, hc.ok.2⟩,
    trivial⟩ (List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩), ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hap
  · refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩
    change (mleEnv m0 m).load 0 144 8 = m0.regs.X4.toBitVec + BitVec.ofInt 64 0
    rw [Sumcheck.load_word hw, show BitVec.ofInt 64 0 = (0#64) from rfl, BitVec.add_zero]

/-- Blocks 36–39 evaluate the pack polynomial and the two equality factors. -/
theorem factors (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : MulSpec) (hmle : MleSpec) (heq : EqSpec)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b36Offset)) (hb : Body m0 st.data)
    (data : DataAt a m0 t p sl gamma value st.data)
    (h19 : st.data.regs.X19 = m0.regs.X2) (h22 : st.data.regs.X22.toBitVec = oA m0)
    (h24 : st.data.regs.X24.toBitVec = off (oA m0) 8)
    (cont : ∀ z, z.pc = Host.addrOf (k + b40Offset) → Body m0 z.data → Stable m0 st.data z.data →
      z.data.regs.X22.toBitVec = oA m0 →
      Pair z.data .X23 .X25 = multilinearEval claim.mu ((p.extract 0 inst.size).extract 0 4) *
        eqEval (claim.point.extract 0 (inst.size - 4)) ((p.extract 0 inst.size).extract 4 (p.extract 0 inst.size).size) →
      ewRet z.data = eqEval inst (p.extract 0 inst.size) → Eventually (step1 Host.exe) R z) :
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
  have mu : Source m0 st.data (off m0.regs.X4.toBitVec 24) claim.mu :=
    ⟨cgeom.sub (by decide : 24 < 768) (by rw [hmus]; decide), hma⟩
  have lead : Source m0 st.data (off (oA m0) 8) (p.extract 0 4) := by
    refine ⟨ogeom.sub (by decide : 8 < 1608) (by rw [hp4]; decide), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract data.out.1.2.2 0 4
  have cp : Source m0 st.data (off m0.regs.X4.toBitVec 288) (claim.point.extract 0 (inst.size - 4)) := by
    refine ⟨cgeom.sub (by decide : 288 < 768) (by rw [hclaim]; change 288 + 16 * (inst.size - 4) ≤ 768; omega), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract hcp 0 (inst.size - 4)
  have ptail : Source m0 st.data (off (oA m0) 72) (p.extract 4 inst.size) := by
    refine ⟨ogeom.sub (by decide : 72 < 1608) (by rw [htail]; change 72 + 16 * (inst.size - 4) ≤ 1608; omega), ?_⟩
    simpa only [off, NativeRustcVm.addr_add_add] using ewsAt_extract data.out.1.2.2 4 inst.size
  have pstep : Source m0 st.data (off (oA m0) 8) (p.extract 0 inst.size) := by
    refine ⟨ogeom.sub (by decide : 8 < 1608) (by rw [hstep]; change 8 + 16 * inst.size ≤ 1608; omega), ?_⟩
    simpa only [off, Nat.mul_zero, NativeRustcVm.addr_add_zero] using ewsAt_extract data.out.1.2.2 0 inst.size
  have hshort : (m0.regs.X2 - 4).toNat = inst.size - 4 := by
    change (m0.regs.X2 - 4).toBitVec.toNat = _
    rw [UInt64.toBitVec_sub]
    exact (NativeRustcVm.toNat_sub_ofNat (show 4 ≤ m0.regs.X2.toBitVec.toNat by rw [UInt64.toNat_toBitVec, ← hn]; exact hlo)).trans (by rw [UInt64.toNat_toBitVec, ← hn])
  obtain ⟨hwf, hm⟩ := match_mle h hb data.w144
  refine block hp b36_in_code (by simp [b36]) e36 hpc hb ⟨fun _ _ ↦ rfl, fun _ hp ↦ hp⟩ hwf hm
    rfl (by decide) rfl fun c36 hm36 pc36 hb36 hs36 ↦ ?_
  have hml' : (mleEnv m0 st.data).load 1 16 8 = 16#64 := Sumcheck.load_word hml
  have hl144 : (mleEnv m0 st.data).load 0 144 8 = m0.regs.X4.toBitVec := Sumcheck.load_word data.w144
  refine mle h hmle hb36 hs36 pc36 mu lead (by rw [hp4]; decide)
    (UInt64.toBitVec_inj.mp ((hm36.regs .X0 _ rfl).trans (hm36.regs .X2 _ rfl).symm))
    ?_ ?_ (by exact (hm36.regs .X3 _ rfl).trans h24) (by rw [hp4]; exact congrArg BitVec.toNat (hm36.regs .X4 _ rfl))
    fun z37 pc37 hb37 hs37 hmle37 save37 ↦ ?_
  · rw [show c36.data.regs.X1.toBitVec = _ from hm36.regs .X1 _ rfl]
    simp [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, hml', hl144]
  · change (c36.data.regs.getXReg .X2).toBitVec.toNat = claim.mu.size
    rw [hm36.regs .X2 _ rfl, hmus]
    simp [Sym.eval, SBool.eval, CmpOp.apply, hml']
  have pc37' := pc37.trans (by rw [Nat.add_assoc, b36_next])
  have d37 := hs37.data h data
  obtain ⟨wf37, m37⟩ := match_body h hb37
  refine block hp b37_in_code (by simp [b37]) e37 pc37' hb37 hs37 wf37 m37 rfl (by decide) rfl
    fun c37 hm37 pc38 hb37' hs37' ↦ ?_
  refine eval₂ h (by decide : 272 + eqEvalStack ≤ keccakOpenStack) heq hb37' hs37' pc38 cp ptail
    (congrArg UInt64.toBitVec (loaded (r := .X0) hm37 rfl d37.w24)) ?_ ?_ ?_
    fun z38 pc38' hb38 hs38 hpack save38 ↦ ?_
  · change (c37.data.regs.getXReg .X1).toNat = _
    rw [loaded hm37 rfl d37.w40, hshort, hclaim]
  · rw [show c37.data.regs.X2.toBitVec = _ from hm37.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + 72#64) ((congrArg UInt64.toBitVec (save37.1 .X22 rfl)).trans
      ((hm36.regs .X22 _ rfl).trans h22))
  · change (c37.data.regs.getXReg .X3).toNat = _
    rw [loaded hm37 rfl d37.w40, hshort, htail]
  refine block hp b38_in_code (by simp [b38]) e38 (pc38'.trans (by rw [Nat.add_assoc, b37_next]))
    hb38 hs38 (Env.wf_nil _) (match_nil _) rfl (by decide) rfl fun c38 hm38 pc39 hb38' hs38' ↦ ?_
  have amle : ewRet c38.data = multilinearEval claim.mu (p.extract 0 4) := by
    change Pair c38.data .X0 .X1 = _
    unfold Pair
    rw [moved hm38 (r' := .X23) rfl, moved hm38 (r' := .X25) rfl, save38.1 .X23 rfl, save38.1 .X25 rfl,
      moved hm37 (r' := .X0) rfl, moved hm37 (r' := .X1) rfl]
    exact hmle37
  have ae : Pair c38.data .X2 .X3 =
      eqEval (claim.point.extract 0 (inst.size - 4)) (p.extract 4 inst.size) := by
    unfold Pair
    rw [moved hm38 (r' := .X0) rfl, moved hm38 (r' := .X1) rfl]
    exact hpack
  refine mul h hmul hb38' hs38' pc39 amle ae fun z39 pc39' hb39 hs39 hinput save39 ↦ ?_
  have hkeep (r : XReg) (hr : r = .X19 ∨ r = .X22 ∨ r = .X24) :
      z39.data.regs.getXReg r = st.data.regs.getXReg r := by
    rcases hr with rfl | rfl | rfl <;>
      rw [save39.1 _ rfl, moved hm38 rfl, save38.1 _ rfl, moved hm37 rfl,
        save37.1 _ rfl, moved hm36 rfl]
  obtain ⟨wf39, m39⟩ := match_body h hb39
  refine block hp b39_in_code (by simp [b39]) e39 (pc39'.trans (by rw [Nat.add_assoc, b38_next]))
    hb39 hs39 wf39 m39 rfl (by decide) rfl fun c39 hm39 pc40 hb39' hs39' ↦ ?_
  have d39 := hs39.data h data
  refine eval₂ h (by decide : 272 + eqEvalStack ≤ keccakOpenStack) heq hb39' hs39' pc40
    (instance_source h hb) pstep (congrArg UInt64.toBitVec (loaded (r := .X0) hm39 rfl d39.w112)) ?_ ?_ ?_
    fun z40 pc40' hb40 hs40 heq40 save40 ↦ ?_
  · change (c39.data.regs.getXReg .X1).toNat = _
    rw [moved hm39 (r' := .X19) rfl, hkeep .X19 (by decide), show st.data.regs.getXReg .X19 = _ from h19, ← hn]
  · change (c39.data.regs.getXReg .X2).toBitVec = _
    rw [moved hm39 (r' := .X24) rfl, hkeep .X24 (by decide)]
    exact h24
  · change (c39.data.regs.getXReg .X3).toNat = _
    rw [moved hm39 (r' := .X19) rfl, hkeep .X19 (by decide), show st.data.regs.getXReg .X19 = _ from h19, ← hn, hstep]
  refine cont z40 (pc40'.trans (by rw [Nat.add_assoc, b39_next])) hb40 hs40 ?_ ?_ heq40
  · change (z40.data.regs.getXReg .X22).toBitVec = _
    rw [save40.1 .X22 rfl, moved hm39 (r' := .X22) rfl, hkeep .X22 (by decide)]
    exact h22
  · unfold Pair
    rw [save40.1 .X23 rfl, save40.1 .X25 rfl, moved hm39 (r' := .X0) rfl, moved hm39 (r' := .X1) rfl, htake, hdrop]
    exact hinput

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
