module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Challenge
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Prepare
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Values
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.LocalCheck
import NativeRustcVmArm.Bus.GkrModel

/-! From the successful first check to the input of the factorized local reduction. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region EWAt EWsAt WordAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off weightsOff weightsBytes scratchBytes claimBytes)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

private theorem ws_apart (h : VerifyLayerPre a s c m0) {i j : Nat}
    (hi : i < (writable m0).length) (hj : j < (writable m0).length) (hne : i ≠ j) :
    Apart (writable m0)[i].addr (writable m0)[i].size (writable m0)[j].addr (writable m0)[j].size := by
  have ha := NativeRustcVm.Disjoint.apart (pre_areas h).2.1 (i := i + 1) (j := j + 1)
    (by simpa only [List.length_cons, Nat.succ_eq_add_one] using Nat.succ_lt_succ hi)
    (by simpa only [List.length_cons, Nat.succ_eq_add_one] using Nat.succ_lt_succ hj) (by omega)
  exact ha

private theorem claim_apart_ts (h : VerifyLayerPre a s c m0) :
    Apart (cA m0) claimBytes (tA m0) tstateBytes :=
  ws_apart h (i := 1) (j := 0) (show 1 < 3 by native_decide) (show 0 < 3 by native_decide) (by native_decide)

private theorem scratch_apart_ts (h : VerifyLayerPre a s c m0) :
    Apart (sA m0) scratchBytes (tA m0) tstateBytes :=
  ws_apart h (i := 2) (j := 0) (show 2 < 3 by native_decide) (show 0 < 3 by native_decide) (by native_decide)

private theorem keep_input (h : VerifyLayerPre a s c m0) {d : DataMem} (hs : BeforeLocal m0 m0.dmem d)
    {w : Region} (hw : w ∈ writable m0) (hsep : Apart w.addr w.size (tA m0) tstateBytes)
    {o : Nat} {bs : List UInt8} (hn : o + bs.length ≤ w.size)
    (hbs : NativeRustcVm.BytesAt m0.dmem (off w.addr o) bs) : NativeRustcVm.BytesAt d (off w.addr o) bs := by
  have hnw := (ws_ok h hw).2
  refine hbs.of_sameOutside hs fun i hi hq ↦ ?_
  rw [off, NativeRustcVm.addr_add_add] at hq
  have hj : o + i < w.size := by omega
  exact hq.elim (NativeRustcVm.Apart.not_inRange_add (ws_stack h hw) hnw (Bus.stack_noWrap h.1) hj)
    (NativeRustcVm.Apart.not_inRange_add hsep hnw (pre_ts h).footprint.1.2 hj)

private theorem keep_weights (h : VerifyLayerPre a s c m0) {d : DataMem} (hs : BeforeLocal m0 m0.dmem d) :
    NativeRustcVm.KeccakGkr.WeightsAt d (layerInputWeights m0) c := by
  obtain ⟨hl, hw⟩ := pre_weights h
  have hlen : (c.weights.toList.flatMap NativeRustcVm.ewBytes).length = weightsBytes := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hl]; rfl
  refine ⟨hl, ?_⟩
  by_cases hz : m0.regs.X2.toNat = 0
  · simp only [layerInputWeights, hz, ↓reduceIte] at hw ⊢
    have hsrc : EWsAt m0.dmem (off (sA m0) 0) c.weights.toList := by
      rw [off, NativeRustcVm.addr_add_zero]
      exact hw
    have hh : EWsAt d (off (sA m0) 0) c.weights.toList :=
      keep_input h hs (w := ⟨sA m0, scratchBytes⟩) (by simp) (scratch_apart_ts h) (o := 0)
        (by rw [hlen]; exact show 0 + weightsBytes ≤ scratchBytes by native_decide) hsrc
    rw [off, NativeRustcVm.addr_add_zero] at hh
    exact hh
  · simp only [layerInputWeights, hz, ↓reduceIte] at hw ⊢
    exact keep_input h hs (w := ⟨sA m0, scratchBytes⟩) (by simp) (scratch_apart_ts h) (o := weightsOff)
      (by rw [hlen]; exact show weightsOff + weightsBytes ≤ scratchBytes by native_decide) hw

private theorem keep_claim_point (h : VerifyLayerPre a s c m0) {d : DataMem} (hs : BeforeLocal m0 m0.dmem d) :
    EWsAt d (off (cA m0) 424) c.point.toList := by
  have hc := (pre_claim h).2.2
  have hle : c.point.size ≤ 30 := by
    simpa only [Array.length_toList, NativeRustcVm.KeccakGkr.claimPointCap] using hc.1
  have hh : EWsAt m0.dmem (off (cA m0) 424) c.point.toList := by
    simpa only [off, NativeRustcVm.addr_add_add, NativeRustcVm.KeccakGkr.pointOff] using hc.2.2
  exact keep_input h hs (w := ⟨cA m0, claimBytes⟩) (by simp) (claim_apart_ts h)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; exact show 424 + 24 * c.point.size ≤ 1144 by omega) hh

private theorem claim_point_ok (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    (hs : BeforeLocal m0 m0.dmem m.dmem) (hcl : m.regs.X2.toBitVec = loc m0 2488)
    (hptr : m.regs.X3.toBitVec = off (cA m0) 424) (hlen : c.point.size ≤ 30) :
    SumcheckPointOk m m.regs.X3.toBitVec (tA m0) (loc m0 1744) c.point c.point.size sumcheckLayerStack := by
  have cx := ctx h
  have hN : frameBytes + sumcheckLayerStack ≤ verifyLayerStack := by native_decide
  have hw : (⟨cA m0, claimBytes⟩ : Region) ∈ writable m0 := by simp
  have hn : NativeRustcVm.NoWrap (cA m0) claimBytes := (ws_ok h hw).2
  have hbd : 424 + 24 * c.point.size ≤ claimBytes := by unfold claimBytes; omega
  have hpos : (cA m0).toNat + 424 < 2 ^ 64 := by
    unfold NativeRustcVm.NoWrap claimBytes at hn
    exact show (cA m0).toNat + 424 < 2 ^ 64 by omega
  have haddr : (off (cA m0) 424).toNat = (cA m0).toNat + 424 := NativeRustcVm.toNat_add_ofNat hpos
  have apart_pt {b : BitVec 64} {n : Nat} (ha : Apart (cA m0) claimBytes b n) :
      Apart (off (cA m0) 424) (24 * c.point.size) b n := by
    exact NativeRustcVm.Apart.mono ha (by rw [haddr]; omega) (by rw [haddr]; omega) le_rfl le_rfl
  have hSt := apart_pt (ws_stack h hw)
  unfold SumcheckPointOk
  rw [hptr, hcl]
  refine ⟨keep_claim_point h hs, NativeRustcVm.NoWrap.sub hn hbd, cx.apart (hb.at_ h) hN hSt,
    apart_pt (claim_apart_ts h), ?_, ?_⟩
  · exact (cx.apart_of_stack (o := 1744) (k := 24 * c.point.size) (show 1744 + 24 * c.point.size ≤ 3904 by omega) hSt).symm
  · exact (cx.apart_of_stack (o := 2488) (by native_decide) hSt).symm

omit [Host] in
private theorem sameFromZero {d d' : DataMem} {o n N : Nat}
    (hs : NativeRustcVm.Layout.Same d d' (loc m0 0) N) (hn : o + n ≤ N) :
    NativeRustcVm.Layout.Same d d' (loc m0 o) n := by
  simpa only [loc, NativeRustcVm.addr_add_zero] using hs.sub hn

omit [Host] in
private theorem word_keep0 {d d' : DataMem} {o N : Nat} {w : UInt64}
    (hs : NativeRustcVm.Layout.Same d d' (loc m0 0) N) (hn : o + 8 ≤ N)
    (hw : WordAt d (loc m0 o) w) : WordAt d' (loc m0 o) w :=
  NativeRustcVm.Layout.WordAt.of_same hw (sameFromZero hs hn) le_rfl

/-- The selected cubic point and both native sumchecks reach the local consistency check,
retaining the claim's original bit weights and the new point and instance-weight buffer. -/
theorem challenge_to_local (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hm : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsu : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hsqr : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (hiw : Spec (Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost)
    (hpv : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hse : ∀ st v, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a st v c.point) (SumcheckLayerPost a st v c.point))
    (hsp : ∀ st v, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a st v) (SumcheckPlainPost a st v))
    (hr : ∀ st, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a st) (ReadScalarsPost a st))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b30Offset)) (hb : Body m0 st.data)
    (hinput : BeforeLocal m0 m0.dmem st.data.dmem)
    {p : Array EW} (hps : p.size = 47) (hpa : EWsAt st.data.dmem (loc m0 104) p.toList)
    {s₁ : TState} (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (hrun : runL s c m0 = rest2 c p s₁)
    (h25 : (st.data.regs.getXReg .X25).toBitVec = layerInputWeights m0)
    (h27 : (st.data.regs.getXReg .X27).toNat = c.point.size)
    (h29 : (st.data.regs.getXReg .X29).toBitVec = off (cA m0) 424)
    (w48 : WordAt st.data.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24)))
    (w56 : WordAt st.data.dmem (loc m0 56) m0.regs.X0)
    (w72 : WordAt st.data.dmem (loc m0 72) m0.regs.X4)
    (w80 : WordAt st.data.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff)))
    (w88 : WordAt st.data.dmem (loc m0 88) m0.regs.X3)
    (cont : ∀ st' s' val pt lp tv, st'.pc = Host.addrOf (k + b46Offset) →
      AtLocalCheck a m0 st'.data s' c (layerS s₁) val pt lp tv →
      runL s c m0 = (if checkB c (sumE (keccakInstanceWeights (layerS s₁))) lp tv val then
        rest6 (layerS s₁) pt lp tv s' else none) → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  let ch := layerS s₁
  let ts₁ := (sqS s₁).2
  let initialClaim := polyEval p ch
  have hlen : c.point.size ≤ 30 := by
    simpa only [Array.length_toList, NativeRustcVm.KeccakGkr.claimPointCap] using (pre_claim h).2.2.1
  refine challenge_run hp h hsq hsqr hm hpc hb ht w56 fun m1 hb1 hch ht1 t1 r1 sm1 hm1 ↦ ?_
  have hpa1 : EWsAt m1.dmem (loc m0 104) p.toList :=
    NativeRustcVm.Layout.BytesAt.of_same hpa (sameFromZero sm1 (show 104 + 1128 ≤ 1232 by native_decide))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hps])
  refine prepare_run hp h hiw hsu hz hpv rfl hb1 hps hpa1 hch ht1
    fun m2 hb2 hcl ht2 hmu hkap x19 r2 sm2 hm2 ↦ ?_
  have hm12 := (hinput.trans hm1).trans hm2
  have ht2r : (m2.regs.getXReg .X20).toBitVec = tA m0 :=
    (congrArg UInt64.toBitVec (r2 .X20 (by simp))).trans t1
  have hp2r : (m2.regs.getXReg .X27).toNat = c.point.size :=
    (congrArg UInt64.toNat ((r2 .X27 (by simp)).trans (r1 .X27 (by simp)))).trans h27
  have heqrun : runL s c m0 = ((sumcheck initialClaim 3 (c.point.map some)).run ts₁).bind
      fun r ↦ rest4 c ch r.1.1 r.1.2 r.2 := hrun
  refine equality_run hp h (hse ts₁ initialClaim) rfl hb2 hcl ht2 ht2r hp2r hlen ?_ heqrun
    fun st3 pt v ts hpc3 hb3 hval hpt ht3 hrun3 r3 hm3 ↦ ?_
  · intro m hb' hd hcl hptr
    have hp' : m.regs.X3.toBitVec = off (cA m0) 424 := (congrArg UInt64.toBitVec (hptr.trans
      ((r2 .X29 (by simp)).trans (r1 .X29 (by simp))))).trans h29
    exact claim_point_ok h hb' (hd.symm ▸ hm12) hcl hp' hlen
  have hn3 : pt.size = c.point.size := by
    rw [← NativeRustcVm.Sumcheck.sumcheckFn_getElem?] at hrun3
    exact Bus.Gkr.sumcheckFn_size initialClaim 3 (c.point[·]?) c.point.size hrun3
  have hp3 : pt.size ≤ 30 := hn3.trans_le hlen
  have hbase := stackBelow_eq hb2.sp ((show frameBytes + sumcheckLayerStack ≤ verifyLayerStack by native_decide).trans h.1.2.1)
  rw [← hbase] at hm3
  have hs3 {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 1744 ∨ 2856 ≤ o) :
      NativeRustcVm.Layout.Same m2.dmem st3.data.dmem (loc m0 o) n :=
    local_same h hb2 (N := sumcheckLayerStack) (p := 1744) (l := 1112) (by native_decide) hon (by native_decide) hd hm3
  have hm123 := hm12.trans
    (before_call h hb2 (N := sumcheckLayerStack) (o := 1744) (n := 1112) (by native_decide) (by native_decide) hm3)
  have hplain : runL s c m0 = rest4 c ch pt v ts := by rw [heqrun, hrun3]; rfl
  have t3r := (congrArg UInt64.toBitVec (r3 .X20 (by simp))).trans ht2r
  refine plain_run hp h hz (hsp ts v) hpc3 hb3 hval ht3 t3r hplain
    fun st4 lp val s₄ hpc4 hb4 hval4 hlp hts4 hrun4 sm4 sk4 hm4 r4 ↦ ?_
  have hn4 : lp.size = 11 := by
    rw [← NativeRustcVm.Sumcheck.sumcheckFn_none] at hrun4
    exact Bus.Gkr.sumcheckFn_size v 4 (fun _ ↦ none) 11 hrun4
  have hspills : NativeRustcVm.Layout.Same st.data.dmem st4.data.dmem (loc m0 0) 104 :=
    (sameFromZero sm1 (by native_decide)).trans (sm2.trans ((hs3 (by native_decide) (.inl (by native_decide))).trans
      (sameFromZero sm4 (by native_decide))))
  have hread : runL s c m0 = rest5 c ch pt lp val s₄ := by
    rw [hplain, rest4, show LeanVM.Protocol.Verifier.keccakLocalBits = 11 from rfl, hrun4]
    rfl
  have t4r : st4.data.regs.X20.toBitVec = tA m0 :=
    (congrArg UInt64.toBitVec (r4 .X20 (by simp))).trans t3r
  have x194r : st4.data.regs.X19.toBitVec = loc m0 2488 :=
    (congrArg UInt64.toBitVec ((r4 .X19 (by simp)).trans (r3 .X19 (by simp)))).trans x19
  refine values_run hp h hz (hr s₄) hpc4 hb4 hts4 hval4 (word_keep0 hspills (by native_decide) w72) t4r x194r hread
    fun m5 tv s₅ hb5 args5 ht5 htv hntv hrun5 hm5 sm5 r5 ↦ ?_
  have hspills5 := hspills.trans (sm5 0 104 (by native_decide) (.inl (by native_decide)))
  have hpt5 : EWsAt m5.dmem (loc m0 1744) pt.toList := by
    have he : 24 * pt.size ≤ 720 := by omega
    have hkeep := (sameFromZero sm4 (o := 1744) (n := 720) (by native_decide)).trans
      (sm5 1744 720 (by native_decide) (.inl (by native_decide)))
    exact NativeRustcVm.Layout.BytesAt.of_same hpt hkeep
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; exact he)
  have hlp5 : EWsAt m5.dmem (loc m0 2488) lp.toList :=
    NativeRustcVm.Layout.BytesAt.of_same hlp (sm5 2488 264 (by native_decide) (.inl (by native_decide)))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hn4])
  have hmu5 := NativeRustcVm.Layout.BufEWAt.of_same hmu
    ((hs3 (o := 1352) (n := 392) (by native_decide) (.inl (by native_decide))).trans
      ((sameFromZero sm4 (by native_decide)).trans (sm5 1352 392 (by native_decide) (.inl (by native_decide))))) (by native_decide)
  have hkap5 := NativeRustcVm.Layout.EWAt.of_same hkap
    ((hs3 (o := 3736) (n := 24) (by native_decide) (.inr (by native_decide))).trans
      (sk4.trans (sm5 3736 24 (by native_decide) (.inr (by native_decide))))) le_rfl
  have r25 := (r5 .X25 (by simp)).trans ((r4 .X25 (by simp)).trans ((r3 .X25 (by simp)).trans
    ((r2 .X25 (by simp)).trans (r1 .X25 (by simp)))))
  have r27 := (r5 .X27 (by simp)).trans ((r4 .X27 (by simp)).trans ((r3 .X27 (by simp)).trans
    ((r2 .X27 (by simp)).trans (r1 .X27 (by simp)))))
  exact cont ⟨m5, Host.addrOf (k + b46Offset)⟩ s₅ val pt lp tv rfl
    ⟨hb5, ht5, hpt5, hp3, hlp5, keep_weights h ((hm123.trans hm4).trans hm5), hn4, htv, hntv,
      hkap5, hmu5, word_keep0 hspills5 (by native_decide) w56, word_keep0 hspills5 (by native_decide) w72,
      word_keep0 hspills5 (by native_decide) w80, word_keep0 hspills5 (by native_decide) w88,
      word_keep0 hspills5 (by native_decide) w48,
      args5.x19, args5.x21, args5.x29, args5.x22, (congrArg UInt64.toBitVec r25).trans h25,
      args5.x26, (congrArg UInt64.toNat r27).trans (h27.trans hn3.symm), args5.x28⟩ hrun5

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
