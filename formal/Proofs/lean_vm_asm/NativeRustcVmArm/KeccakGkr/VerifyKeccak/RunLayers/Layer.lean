module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Copies
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyLayer.Names

/-! A `verify_layer` call and its success/failure branch. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (Region InAny EWAt EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt scratchBytes weightsOff weightsBytes wordWeightsOff claimBytes rowsOff)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords keccakDepth)

public section

abbrev VerifyLayer [Host] := ∀ a s c, Spec (Labels.label NativeRustcVmArm.Vm.VerifyLayer.entryLabel)
  (VerifyLayerPre a s c) (VerifyLayerPost a s c)

section
variable [Labels] {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

private abbrev tR (m0 : MachineData) : Region := ⟨tA m0, tstateBytes⟩
private abbrev cR (m0 : MachineData) : Region := ⟨loc m0 1248, claimBytes⟩
private abbrev wR (m0 : MachineData) : Region := ⟨scA m0, scratchBytes⟩
private abbrev sideR (m0 : MachineData) : List Region := [tR m0, wR m0]

omit [Labels] in
private theorem side_mem {r : Region} (hr : r ∈ sideR m0) : r ∈ outputs m0 := by
  simp only [sideR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [outputs]

private theorem read_mem {r : Region} (hr : r ∈ [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion]) :
    r ∈ inputs a inst values m0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inputs]

omit [Labels] in
private theorem layer_le : 3648 + verifyLayerStack ≤ verifyKeccakStack := by native_decide

private theorem layer_areas (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0)) :
    Areas m verifyLayerStack [tR m0, cR m0, wR m0] [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion] := by
  have stack_ws : ∀ r ∈ sideR m0, Apart (stackBelow m verifyLayerStack) verifyLayerStack r.addr r.size :=
    fun _ hr ↦ (Sumcheck.Apart.stack_sub (Areas.apart_stack ha (side_mem hr)) hb.sp layer_le hs.2.1).symm
  have loc_ws : ∀ r ∈ sideR m0, Apart r.addr r.size (loc m0 1248) claimBytes :=
    fun _ hr ↦ loc_apart hs (Areas.apart_stack ha (side_mem hr)) (by native_decide)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hor : r ∈ sideR m0 ∨ r = cR m0 ∨ r ∈ [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | hr
      all_goals simp_all [sideR]
    rcases hor with hr | rfl | hr
    · exact outer_ok ha hb (.inl (side_mem hr))
    · exact loc_ok hs hb (by native_decide)
    · exact outer_ok ha hb (.inr (read_mem hr))
  · simp only [NativeRustcVm.disjoint_cons_iff, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · intro r hr
      rcases hr with rfl | rfl | rfl
      · exact stack_ws _ (by simp [sideR])
      · exact stack_apart_loc hs hb layer_le (by decide : 1248 + claimBytes ≤ 3648)
      · exact stack_ws _ (by simp [sideR])
    · intro r hr
      rcases hr with rfl | rfl
      · exact loc_ws (tR m0) (by simp [sideR])
      · exact Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
    · intro r hr
      subst r
      exact (loc_ws (wR m0) (by simp [sideR])).symm
    · simp
  · intro w hw r hr
    have hr' := read_mem (inst := inst) (values := values) (m0 := m0) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (Sumcheck.Apart.stack_sub (Areas.stack_rs ha hr').symm hb.sp layer_le hs.2.1).symm
    · exact Areas.apart_rs ha (by simp [outputs] : tR m0 ∈ outputs m0) hr'
    · exact (loc_apart hs (Areas.stack_rs ha hr').symm (by decide : 1248 + claimBytes ≤ 3648)).symm
    · exact Areas.apart_rs ha (by simp [outputs] : wR m0 ∈ outputs m0) hr'

private theorem layer_rc (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    RcAt m verifyLayerStack := by
  have hs := hpre.1
  have h := body_read hs (mainAreas hpre) hb (r := rcRegion) (by simp [inputs])
  exact NativeRustcVmArm.Transcript.RcAt.callee hpre.2.1 h hs.2.1 frame_le
    (Sumcheck.toNat_sp_sub hb.sp (frame_le.trans hs.2.1)) (by native_decide)

private theorem layer_project (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) : ProjectAt m := by
  have h := body_read hpre.1 (mainAreas hpre) hb (r := projectRegion) (by simp [inputs])
  exact NativeRustcVm.Tables.WordsAt.of_same hpre.2.2.1 h
    (by native_decide : 8 * NativeVm.Model.rmfeProjectW.toList.length ≤ 128)

private theorem layer_rho (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) : RhoAt m := by
  have h := body_read hpre.1 (mainAreas hpre) hb (r := rhoRegion) (by simp [inputs])
  exact BytesAt.of_same hpre.2.2.2.1 h (by native_decide : rhoBytes.length ≤ 100)

private theorem layer_data (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    LayerDataAt m :=
  ⟨BytesAt.of_same hpre.2.2.2.2.1.1 (body_read hpre.1 (mainAreas hpre) hb
    (r := embedRegion) (by simp [inputs])) le_rfl,
   BytesAt.of_same hpre.2.2.2.2.1.2 (body_read hpre.1 (mainAreas hpre) hb
    (r := yInvRegion) (by simp [inputs])) le_rfl⟩

private abbrev LayerWrites (m0 st : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackBelow st verifyLayerStack) verifyLayerStack q ∨
    InRange (loc m0 1248) claimBytes q ∨ InRange (tA m0) tstateBytes q ∨
    InRange (off (scA m0) weightsOff) (rowsOff - weightsOff) q

private theorem body_layer (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    (hv : Saved m m') (hw : SameOutside m.dmem m'.dmem (LayerWrites m0 m)) : Body m0 m' := by
  have ha := mainAreas hpre
  have hs := hpre.1
  have hwsc := (sc_ok ha).2
  refine hb.callIn (N' := verifyLayerStack) (lo := 1248) (n := claimBytes) (outs' := InAny (outputs m0))
    hs.2.1 layer_le (by native_decide) keep_cs
    (fun p hp ↦ ⟨slots_fit p hp, Or.inr (show 2392 ≤ p.1 from (by decide : 2392 ≤ 3568).trans (slots_lower p hp))⟩)
    (fun _ h ↦ h) (fun _ h ↦ body_outside hs ha h) hv
    (NativeRustcVm.SameOutside.mono hw ?_)
  intro q hq
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr ⟨tR m0, by simp [outputs], hq⟩)
  · exact .inr (.inr ⟨wR m0, by simp [outputs], scratch_in hwsc (by native_decide) hq⟩)

private theorem keep_local (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    (hw : SameOutside m.dmem m'.dmem (LayerWrites m0 m)) {o n : Nat}
    (hon : o + n ≤ 3648) (hsep : o + n ≤ 1248 ∨ 1248 + claimBytes ≤ o) :
    Same m.dmem m'.dmem (loc m0 o) n := by
  have ha := mainAreas hpre
  have hs := hpre.1
  have hstk := body_stack hs hb (n := verifyLayerStack) (by native_decide)
  refine Same.of_sameOutside hw fun j hj hq ↦ ?_
  have hp : InRange (base m0 3648) 3648 (loc m0 o + BitVec.ofNat 64 j) := by
    change InRange _ _ (base m0 3648 + BitVec.ofNat 64 o + BitVec.ofNat 64 j)
    rw [addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by native_decide)
  rcases hq with hq | hq | hq | hq
  · have hin := NativeRustcVm.inRange_add (a := loc m0 o) hj (by omega)
    exact NativeRustcVm.Apart.not_inRange (stack_apart_loc hs hb layer_le hon)
      (noWrap_stackBelow hstk) (loc_ok hs hb hon).2 hq hin
  · rw [show loc m0 o + BitVec.ofNat 64 j = loc m0 (o + j) from addr_add_add _ _ _] at hq
    exact Bus.Gkr.not_loc (frame_le.trans hs.2.1) (by native_decide) (by omega) (by omega) hq
  · exact body_outside hs ha ⟨tR m0, by simp [outputs], hq⟩ hp
  · exact body_outside hs ha ⟨wR m0, by simp [outputs], scratch_in (sc_ok ha).2 (by native_decide) hq⟩ hp

private theorem keep_scratch (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    (hw : SameOutside m.dmem m'.dmem (LayerWrites m0 m)) {o n : Nat} (hon : o + n ≤ scratchBytes)
    (hd : o + n ≤ weightsOff ∨ rowsOff ≤ o) : Same m.dmem m'.dmem (off (scA m0) o) n := by
  have ha := mainAreas hpre
  have hs := hpre.1
  have hsc : NativeRustcVm.NoWrap (scA m0) scratchBytes := (sc_ok ha).2
  have hstack := body_stack hs hb (n := verifyLayerStack) (by native_decide)
  have hwMem : wR m0 ∈ outputs m0 := by simp [outputs]
  refine Same.of_sameOutside hw fun j hj hq ↦ ?_
  have hN : scratchBytes ≤ 2 ^ 64 := by native_decide
  have hp := scratch_in hsc hon (NativeRustcVm.inRange_add (a := off (scA m0) o) hj (by omega))
  rcases hq with hq | hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange
      (Sumcheck.Apart.stack_sub (Areas.apart_stack ha hwMem) hb.sp layer_le hs.2.1)
      hsc (noWrap_stackBelow hstack) hp hq
  · exact body_outside hs ha ⟨wR m0, hwMem, hp⟩
      (NativeRustcVmArm.Transcript.inRange_sub (base_noWrap (frame_le.trans hs.2.1))
        (by rw [loc_toNat hs (by decide : 1248 ≤ 3648), base_toNat (frame_le.trans hs.2.1)]; omega)
        (by rw [loc_toNat hs (by decide : 1248 ≤ 3648), base_toNat (frame_le.trans hs.2.1)];
            change _ + 1144 ≤ _; omega) hq)
  · exact NativeRustcVm.Apart.not_inRange
      (Areas.apart_ws ha (i := 1) (j := 0) (by simp [outputs]) (by simp [outputs]) (by native_decide))
      hsc (Areas.ok ha (r := tR m0) (.inl (by simp [outputs]))).2 hp hq
  · rw [show off (scA m0) o + BitVec.ofNat 64 j = scA m0 + BitVec.ofNat 64 (o + j) from addr_add_add _ _ _] at hq
    have hEnd : weightsOff + (rowsOff - weightsOff) = rowsOff := by native_decide
    have hbound : weightsOff + (rowsOff - weightsOff) ≤ scratchBytes := by native_decide
    have hsep : o + j < weightsOff ∨ weightsOff + (rowsOff - weightsOff) ≤ o + j := by
      rw [hEnd]; omega
    exact NativeRustcVm.not_inRange_sub hsc hbound (by omega) hsep hq

end

/-- The symbolic call arguments and the nonvolatile registers, for each unrolled call. -/
structure LayerCall (S : SState) (j : Nat) : Prop where
  mem : S.mem = []
  sp : S.sp = .ptr 0 0
  keep : Keeps bodyS S = true
  x0 : S.reg .X0 = some (.reg .X20)
  x1 : S.reg .X1 = some (.reg .X21)
  x2 : S.reg .X2 = some (.lit j)
  x3 : S.reg .X3 = some (.ptr 0 1248)
  x4 : S.reg .X4 = some (.reg .X19)

structure LayerCheck (S : SState) : Prop where
  mem : S.mem = []
  sp : S.sp = .sp
  keep : Keeps regsS S = true

theorem testBit_ok (st : MachineData) (b : Bool) (h : st.regs.X0 = okWord b) :
    (!((low .W32 ((Env.ofMachine st []).regs .X0)).getLsbD 0)) = !b := by
  have he : (Env.ofMachine st []).regs .X0 = (okWord b).toBitVec := congrArg UInt64.toBitVec h
  rw [he]
  cases b <;> rfl

theorem testZero_ok (st : MachineData) (b : Bool) (h : st.regs.X0 = okWord b) :
    (BitVec.setWidth 32 ((Env.ofMachine st []).regs .X0) == 0#32) = !b := by
  have he : (Env.ofMachine st []).regs .X0 = (okWord b).toBitVec := congrArg UInt64.toBitVec h
  rw [he]
  cases b <;> rfl

section
variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values : Array EW}
  {first cj : KeccakClaimW} {iw : Array EW} {inputValue committed : EW}

/-- Execute one of the twelve calls and transfer the successful reduced claim, or return failure. -/
theorem stepLayer (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0) (hvl : VerifyLayer)
    {j i i' i'' : Nat} (hj : j < keccakDepth) {ds bs : List Directive} {S T : SState} {cb : SBool}
    (hk : ds.IsInfixAt Host.prog i)
    (hx : exec ds bodyS = some (S, .call NativeRustcVmArm.Vm.VerifyLayer.entryLabel))
    (hc : LayerCall S j) (hi' : i + ds.length = i')
    (hb : bs.IsInfixAt Host.prog i')
    (hy : exec bs regsS = some (T, .cond cb label_19))
    (ht : LayerCheck T) (hi'' : i' + bs.length = i'')
    (hcb : ∀ st b, st.regs.X0 = okWord b → cb.eval (Env.ofMachine st []) = !b)
    (hl : LayerState a inst m0 m sj first cj iw inputValue committed)
    (hweights : WeightsAt m.dmem (if j = 0 then scA m0 else off (scA m0) weightsOff) cj)
    (hrun : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
      (layersFrom inst.size j cj >>= fun c ↦ keccakOpen inst.size inst first c committed (iw, inputValue)).run sj)
    (cont : ∀ m' sj' cj', AfterLayers a inst m0 m' sj' first cj' iw inputValue committed →
      (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
        (layersFrom inst.size (j + 1) cj' >>= fun c ↦
          keccakOpen inst.size inst first c committed (iw, inputValue)).run sj' →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf i''⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf i⟩ := by
  have hs := hpre.1
  have ha := mainAreas hpre
  have hwf := body_wf hs hl.body
  have hm := body_match hs hl.body
  have hsz : inst.size = m0.regs.X3.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, hsz, -⟩ := hpre
    exact hsz
  have h4 : 4 ≤ inst.size := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h4, -⟩ := hpre
    exact h4
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hc.mem
  have hf := body_step hs hl.body hwf hm' hc.sp (by rw [hc.mem]; rfl) (keeps_frame hc.keep)
  have hregs := hl.regs.mono (regs_kept hm hm' hc.keep)
  have e0 : st.data.regs.X0.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm' hc.x0).trans hl.regs.x20)
  have e1 : st.data.regs.X1.toNat = inst.size :=
    (congrArg UInt64.toNat ((Bus.Gkr.reg_of hm' hc.x1).trans hl.regs.x21)).trans hsz.symm
  have e2 : st.data.regs.X2.toNat = j := by
    have he := hm'.regs .X2 _ hc.x2
    have hz : st.data.regs.X2.toBitVec = BitVec.ofNat 64 j := he
    rw [← UInt64.toNat_toBitVec, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change j < 12 at hj; omega)]
  have e3 : st.data.regs.X3.toBitVec = loc m0 1248 := match_loc (r := .X3) (o := 1248) hm' hc.x3
  have e4 : st.data.regs.X4.toBitVec = scA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm' hc.x4).trans hl.regs.x19)
  have hcall : VerifyLayerPre a sj cj st.data := by
    unfold VerifyLayerPre
    refine ⟨body_stack hs hf layer_le, layer_rc hpre hf, layer_project hpre hf, layer_rho hpre hf,
      layer_data hpre hf, ?_⟩
    rw [layerInputWeights, e0, e1, e2, e3, e4]
    refine ⟨hd ▸ hl.ts, hd ▸ hl.claimAt, hd ▸ hweights, hj, ?_, layer_areas hs hf ha⟩
    unfold SegmentsFit
    rw [hl.claimSize]
    omega
  refine call_then hpc (hvl a sj cj) hcall fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hok, hw, hsave⟩ := hpost
  rw [e1, e2] at hx0
  rw [e0, e1, e2, e3, e4] at hok
  have hwrite : SameOutside st.data.dmem st2.data.dmem (LayerWrites m0 st.data) := by
    refine NativeRustcVm.SameOutside.mono hw ?_
    intro q hq
    obtain ⟨r, hr, hq⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl hq
    · exact .inr (.inr (.inl (e0 ▸ hq)))
    · exact .inr (.inl (e3 ▸ hq))
    · exact .inr (.inr (.inr (e4 ▸ hq)))
  have hf2 := body_layer hpre hf hsave hwrite
  have hregs2 := hregs.mono fun r hr ↦ hsave.1 r (layer_callee r hr)
  have hm2 := body_regs_match st2.data
  have hwf2 := Env.wf_nil st2.data
  refine Bus.Gkr.at_pc (hpc2.trans (congrArg Host.addrOf hi')) ?_
  refine exec_then hb hy hwf2 hm2 fun st3 hm3 hpc3 ↦ ?_
  have hd3 := hm3.dmem_eq hwf2 ht.mem
  have hf3 := hf2.ofBlock hm2 hm3 hwf2 rfl ht.mem (by rw [ht.sp]; rfl) (by
    intro r hr
    refine ⟨.reg r, ?_, keeps_frame ht.keep r hr⟩
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl)
  have hregs3 := hregs2.mono (regs_kept hm2 hm3 ht.keep)
  rw [layersFrom_succ _ hj, bind_assoc] at hrun
  cases hstep : (verifyKeccakLayer inst.size j cj).run sj with
  | none =>
    have hbr := hcb _ false (by rw [hx0, hstep]; rfl)
    simp only [PcOk, hbr, Bool.not_false, ↓reduceIte] at hpc3
    refine Bus.Gkr.at_pc (hpc3.trans (hp.label label_19_at)) (runFail hp hpre hf3 ?_)
    rw [hrun, run_bind_none hstep]
  | some p =>
    obtain ⟨c', sj'⟩ := p
    have hbr := hcb _ true (by rw [hx0, hstep]; rfl)
    simp only [PcOk, hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine Bus.Gkr.at_pc (hpc3.trans (congrArg Host.addrOf hi'')) ?_
    obtain ⟨hts, hclaim, hweights⟩ := hok c' sj' hstep
    have hfirst := claim_same (hd ▸ hl.firstAt) (keep_local hpre hf hwrite (by native_decide) (by native_decide))
    have hkeepW := keep_scratch hpre hf hwrite (o := 0) (n := weightsBytes) (by native_decide) (by native_decide)
    rw [show off (scA m0) 0 = scA m0 from addr_add_zero _] at hkeepW
    have hfw : WeightsAt st2.data.dmem (scA m0) first := by
      refine ⟨hl.firstWeights.1, NativeRustcVm.Tables.EWsAt.of_same (hd ▸ hl.firstWeights.2) hkeepW ?_⟩
      rw [Array.length_toList, hl.firstWeights.1]; native_decide
    have hiw := keep_scratch hpre hf hwrite (o := wordWeightsOff + 24 * keccakOutputWords)
      (n := 24 * keccakInputWords) (by native_decide) (by native_decide)
    have hiw' := NativeRustcVm.Tables.EWsAt.of_same (hd ▸ hl.inputsAt) hiw
      (by rw [Array.length_toList, hl.inputSize])
    obtain ⟨hpoint, hmu⟩ := layer_sizes hstep
    have hin := EWAt.of_same (hd ▸ hl.inputAt) (keep_local hpre hf hwrite (by native_decide) (by native_decide)) le_rfl
    have hcomm := EWAt.of_same (hd ▸ hl.committedAt) (keep_local hpre hf hwrite (by native_decide) (by native_decide)) le_rfl
    exact cont st3.data sj' c'
      ⟨⟨hf3, hregs3, hd3 ▸ hts, hd3 ▸ hfirst, hd3 ▸ hclaim, hd3 ▸ hfw,
        hd3 ▸ hiw', hl.inputSize, hl.firstSize, hpoint.trans hl.claimSize, hd3 ▸ hin, hd3 ▸ hcomm⟩,
        hd3 ▸ hweights, hmu⟩
      (hrun.trans (run_bind_some hstep))

end

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
