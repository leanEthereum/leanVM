module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimCall
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names

/-! Relocate the returned payload through the compiler's staging slot. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt WordAt EWAt BytesAt)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes weightsBytes muOff pointOff)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev CopySpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

end

public section

variable [Host] {k : Nat} {m d d' : MachineData} {a : Region} {s tr : TState}
  {inst values : Array EW} {first : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}
  {Q : MachineState → Prop}

omit [Host] in
private theorem claim_copy {p q : BitVec 64} {c : KeccakClaimW} {dm dn : DataMem}
    (h : ClaimAt dm p c) (hc : NativeRustcVm.BytesAt dn q (bytesOf dm p claimBytes)) : ClaimAt dn q c := by
  obtain ⟨hv, ⟨hm, hml, hms⟩, ⟨hp, hpl, hps⟩⟩ := h
  refine ⟨?_, ⟨hm, ?_, ?_⟩, ⟨hp, ?_, ?_⟩⟩
  · unfold EWAt at hv ⊢
    have hb := bytes_copy (o := 0) (bs := NativeRustcVm.ewBytes c.value)
      (by rw [NativeRustcVm.addr_add_zero]; exact hv) hc (by rw [NativeRustcVm.length_ewBytes]; decide)
    rwa [NativeRustcVm.addr_add_zero] at hb
  · exact bytes_copy (o := muOff) hml hc (by rw [NativeRustcVm.length_wordBytes]; decide)
  · change EWsAt dn (off q muOff + 8#64) _
    rw [show off q muOff + 8#64 = off q (muOff + 8) from off_add q muOff 8]
    change EWsAt dm (off p muOff + 8#64) _ at hms
    rw [show off p muOff + 8#64 = off p (muOff + 8) from off_add p muOff 8] at hms
    exact bytes_copy (o := muOff + 8) hms hc (by
      rw [NativeRustcVm.length_ewsBytes]; change c.mu.toList.length ≤ 16 at hm; change 32 + 24 * c.mu.toList.length ≤ 1144; omega)
  · exact bytes_copy (o := pointOff) hpl hc (by rw [NativeRustcVm.length_wordBytes]; decide)
  · change EWsAt dn (off q pointOff + 8#64) _
    rw [show off q pointOff + 8#64 = off q (pointOff + 8) from off_add q pointOff 8]
    change EWsAt dm (off p pointOff + 8#64) _ at hps
    rw [show off p pointOff + 8#64 = off p (pointOff + 8) from off_add p pointOff 8] at hps
    exact bytes_copy (o := pointOff + 8) hps hc (by
      rw [NativeRustcVm.length_ewsBytes]; change c.point.toList.length ≤ 30 at hp
      change 424 + 24 * c.point.toList.length ≤ 1144; omega)

omit [Host] in
private theorem copied_options {dm dn : DataMem} {p : BitVec 64}
    (h : Same dm dn p claimBytes) : bytesOf dn p claimBytes = bytesOf dm p claimBytes := by
  unfold NativeRustcX64.bytesOf
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

private theorem copy_local {st : MachineState} {env : Env} {next : Int64} {src dst : Nat}
    (g : CallGeometry (s := s) m st.data a inst values 0 callOff)
    (hcp : CopySpec) (hpc : PcOk env (.call "memcpy") next st)
    (hSrc : bodyOff ≤ src) (hDst : bodyOff ≤ dst) (hEnd : src + claimBytes ≤ 3760) (hEnd' : dst + claimBytes ≤ 3760)
    (hap : dst + claimBytes ≤ src ∨ src + claimBytes ≤ dst)
    (hdi : reg st.data .rdi = off (frontBase m) dst) (hsi : reg st.data .rsi = off (frontBase m) src)
    (hn : (reg st.data .rdx).toNat = claimBytes)
    (cont : ∀ fin : MachineState, fin.pc = next → FrontBody m bodyOff fin.data →
      NativeRustcVm.BytesAt fin.data.dmem (off (frontBase m) dst) (bytesOf st.data.dmem (off (frontBase m) src) claimBytes) →
      Writes st.data fin.data 0 [fLocal m dst claimBytes] → Saved st.data fin.data →
      Eventually (step1 Host.exe) Q fin) : Eventually (step1 Host.exe) Q st := by
  have hd := localOk g hDst (hEnd'.trans (by decide)) (by decide)
  have hs := localOk g hSrc (hEnd.trans (by decide)) (by decide)
  have hat := (g.localRegion hDst (hEnd'.trans (by decide)) (by decide)).2
  have hP : MemcpyPre st.data := by
    unfold MemcpyPre
    dsimp only
    rw [hdi, hsi, hn]
    refine ⟨g.stack, hd.1, hs.1, hd.2, hs.2,
      batchLocalApart g.outer.1 (hEnd'.trans (by decide)) (hEnd.trans (by decide)) (by decide) (by decide) hap, ?_⟩
    change NativeRustcVm.Apart (off (frontBase m) dst) claimBytes (rspOf st.data) 8
    simpa [stackBelow] using (Apart.symm' hat)
  refine call_then hpc hcp hP fun fin hpc' hsp hpost ↦ ?_
  unfold MemcpyPost at hpost
  dsimp only at hpost
  rw [hdi, hsi, hn] at hpost
  obtain ⟨_, hC, hW, hsv⟩ := hpost
  have hw : Writes st.data fin.data 0 [fLocal m dst claimBytes] := by
    intro q hq
    apply hW
    exact fun hq' ↦ hq ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq'⟩
  exact cont fin hpc' (frontCallBody g (by decide) (call_cover_local g.outer hEnd') hw hsv hsp) hC hw hsv

private theorem keep_core {c : MachineData} {dst : Nat}
    (g : CallGeometry (s := s) m c a inst values 0 callOff)
    (h : CopyCore m a tr first committed inputs d) (hs : SetupSame m d c 40) (hk : Kept d.dmem c.dmem)
    (hf : FrontBody m bodyOff d') (hw : Writes c d' 0 [fLocal m dst claimBytes]) (hsv : Saved c d')
    (hlo : inputValueOff + 24 ≤ dst) (hh : dst + claimBytes ≤ 3760) (hr : reg d' .rbx = reg d .rbx) :
    CopyCore m a tr first committed inputs d' := by
  have hAbove : bodyOff ≤ dst := (by decide : bodyOff ≤ inputValueOff + 24).trans hlo
  have hEnd := hh.trans (by decide : 3760 ≤ frameSize + 8)
  have ht := setup_transcript g.outer h.transcript hk (by decide : 40 ≤ frameSize + 8) hs
  have hLoc {j n : Nat} (hj : bodyOff ≤ j) (hn : j + n ≤ inputValueOff + 24) (hpos : 0 < n) :=
    (setup_local g.outer.1 hs hj (hn.trans (by decide))).trans
      (local_call_same g hw hj hAbove (hn.trans (by decide)) hEnd hpos (by decide) (.inl (hn.trans hlo)))
  have hSc : Same d.dmem d'.dmem (keccakScratch m) NativeRustcVm.KeccakGkr.scratchBytes :=
    (setup_outer g.outer (by decide) hs (List.mem_append_left _ scratch_mem)).trans
      (ext_local_same g hw hAbove hEnd (by decide) (.inl scratch_mem))
  refine ⟨hf, call_local_tape g hAbove hEnd (by decide) ht hsv hw,
    ⟨NativeRustcVm.Layout.WordAt.of_same h.spill.log (hLoc (j := logOff) (n := 8) (by decide) (by decide) (by decide)) le_rfl,
      NativeRustcVm.Layout.WordAt.of_same h.spill.instAddr (hLoc (j := instOff) (n := 8) (by decide) (by decide) (by decide)) le_rfl⟩,
    NativeRustcVm.Layout.EWAt.of_same h.committedAt (hLoc (j := committedOff) (n := 24) (by decide) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.inputAt (hLoc (j := inputValueOff) (n := 24) (by decide) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.inputWeights (hSc.sub (o := inputWeightsOff) (k := 24 * keccakInputWords) (by decide +kernel))
      (by rw [Array.length_toList, h.inputLen]), h.inputLen,
    ⟨h.initialWeights.1, NativeRustcVm.Tables.EWsAt.of_same (n := weightsBytes) h.initialWeights.2 ?_ (by
      rw [Array.length_toList, h.initialWeights.1]; decide +kernel)⟩, hr.trans h.transcriptReg⟩
  simpa only [off_zero] using hSc.sub (o := 0) (k := weightsBytes) (by decide)

private theorem copy_block (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hcp : CopySpec) (h : CopyCore m a tr first committed inputs d)
    {j next src dst : Nat} {b : List Directive} {S T : SState} {rs : List (BitVec 64 × Nat)}
    (hplace : b.IsInfixAt code j) (hne : b ≠ []) (hrun : exec b S = some (T, .call "memcpy"))
    (hnext : j + b.length = next)
    (hwf : (frontEnv m d rs (Host.addrOf (k + next)).toBitVec).WF)
    (hm : Match (frontEnv m d rs (Host.addrOf (k + next)).toBitVec) S d)
    (hmid : MidOk frameSize callOff frontSlots T = true) (hmem : writesBelow T bodyOff)
    (hSrc : bodyOff ≤ src) (hDst : inputValueOff + 24 ≤ dst)
    (hEnd : src + claimBytes ≤ 3760) (hEnd' : dst + claimBytes ≤ 3760)
    (hap : dst + claimBytes ≤ src ∨ src + claimBytes ≤ dst)
    (hx : T.reg .rdi = some (.ptr 0 (Int.ofNat dst))) (hy : T.reg .rsi = some (.ptr 0 (Int.ofNat src)))
    (hz : T.reg .rdx = some (.lit claimBytes)) (hbx : T.reg .rbx = some (.reg .rbx))
    (hsrc : ClaimAt d.dmem (off (frontBase m) src) first)
    (cont : ∀ c d', Match (frontEnv m d rs (Host.addrOf (k + next)).toBitVec) T c → Saved c d' →
      CopyCore m a tr first committed inputs d' → ClaimAt d'.dmem (off (frontBase m) dst) first →
      (∀ j n, bodyOff ≤ j → j + n ≤ frameSize + 8 → 0 < n → (j + n ≤ dst ∨ dst + claimBytes ≤ j) →
        Same d.dmem d'.dmem (off (frontBase m) j) n) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + next)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + j)⟩ := by
  refine frontBlock hp hpre.1 h.frame hplace hne hrun hwf hm (fun _ _ ↦ by rw [hnext]) hmid
    (fun w hw ↦ ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩) fun st hb hmt hpc ↦ ?_
  have g : CallGeometry (s := s) m st.data a inst values 0 callOff := geom hpre hb (by decide) (by decide)
  have hdi : reg st.data .rdi = off (frontBase m) dst := (hmt.regs _ _ hx).trans (eval_ptr0 dst)
  have hsi : reg st.data .rsi = off (frontBase m) src := (hmt.regs _ _ hy).trans (eval_ptr0 src)
  have hdx : (reg st.data .rdx).toNat = claimBytes := by
    rw [matchedReg hmt hz]
    change (BitVec.ofNat 64 claimBytes).toNat = claimBytes
    decide
  have hs := block_prefix hwf hmt hmem (by decide)
  rw [hnext] at hpc
  refine copy_local g hcp hpc hSrc ((by decide : bodyOff ≤ inputValueOff + 24).trans hDst) hEnd hEnd' hap
    hdi hsi hdx fun fin hpc' hf hC hW hsv ↦ ?_
  have hRe := (hsv.1 .rbx rfl).trans (hmt.regs .rbx (.reg .rbx) hbx)
  have hCore := keep_core g h hs (hmt.kept hwf) hf hW hsv hDst hEnd' hRe
  have hC' : ClaimAt fin.data.dmem (off (frontBase m) dst) first := by
    rw [copied_options (setup_local hpre.1 hs hSrc (hEnd.trans (by decide)))] at hC
    exact claim_copy hsrc hC
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ _ hmt hsv hCore hC' (fun j n hj hjn hn ha ↦
    (setup_local hpre.1 hs hj hjn).trans
      (local_call_same g hW hj ((by decide : bodyOff ≤ inputValueOff + 24).trans hDst)
        hjn (hEnd'.trans (by decide)) hn (by decide) ha))

/-- The first copy loads the exact `memcpy` GOT slot. The next two reuse that saved target. -/
theorem claim_copies (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hcp : CopySpec)
    (h : CopyCore m a tr first committed inputs d) (hsrc : ClaimAt d.dmem (off (frontBase m) (runningOff + 8)) first)
    (hinput : reg d .r15 = off (frontBase m) inputValueOff)
    (cont : ∀ d', LayerCarry m a tr first first committed inputs 0 d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b17Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b14Offset)⟩ := by
  let E := frontEnv m d [(gotAddr "memcpy", 8)] (Host.addrOf (k + b15Offset)).toBitVec
  have hG := outer_got hpre
  have hd := hG.1 "memcpy" (by simp)
  have hwf : E.WF := fr_wf1 h.frame hpre.1 frame_le (hG.mapped (by simp)) hd.2.1
    (Apart.symm' (apart_frame hd.2.2.1 hpre.1.1 frame_le))
  have hm : Match E memcpyS d := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.fr.rsp_eval, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr, gotLabel], trivial⟩
    · intro i hi
      have g : CallGeometry (s := s) m d a inst values 0 bodyOff := geom hpre h.frame (by decide) (by decide)
      simpa [E, Sym.eval, Env.base, frameEnv, off] using (g.got [] (by simp)).byte (by simp : "memcpy" ∈ _) hi
  obtain ⟨h14, hw14⟩ := front_frames.2.2.2.2.2.2.2.2.2.1
  refine copy_block (src := runningOff + 8) (dst := stageOff) hp hpre hcp h b14_in_code (by decide) front_b14 b14_next hwf hm
    (after_eq front_b14 ▸ h14) (after_eq front_b14 ▸ hw14) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hsrc fun c fin hM hV hF hStage _ ↦ ?_
  rw [← after_eq front_b14] at hM
  have hr14 : reg fin .r14 = off (frontBase m) stageOff :=
    (hV.1 .r14 rfl).trans ((hM.regs .r14 (.ptr 0 2616) (by decide +kernel)).trans (eval_ptr0 stageOff))
  have hr12 : reg fin .r12 = (Kraken.Labels.label! "memcpy").toBitVec :=
    (hV.1 .r12 rfl).trans (hM.regs .r12 (.label "memcpy") (by decide +kernel))
  have hr13 : reg fin .r13 = off (frontBase m) inputValueOff :=
    (hV.1 .r13 rfl).trans ((hM.regs .r13 (.reg .r15) (by decide +kernel)).trans hinput)
  let E' := frontEnv m fin [] (Host.addrOf (k + b16Offset)).toBitVec
  have hwf' : E'.WF := fr_wf0 hF.frame hpre.1 frame_le
  have hm' : Match E' copyAgainS fin := match_ofMachine ⟨rfl, trivial⟩
    ⟨hF.frame.fr.rsp_eval, hr14.trans (eval_ptr0 stageOff).symm, hr12, trivial⟩ trivial trivial trivial
  obtain ⟨h15, hw15⟩ := front_frames.2.2.2.2.2.2.2.2.2.2.1
  refine copy_block (src := stageOff) (dst := firstOff) hp hpre hcp hF b15_in_code (by decide) front_b15 b15_next hwf' hm'
    (after_eq front_b15 ▸ h15) (after_eq front_b15 ▸ hw15) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hStage fun c' fin' hM' hV' hF' hFirst hSame ↦ ?_
  rw [← after_eq front_b15] at hM'
  have hStage' := claim_of_same hStage (hSame stageOff claimBytes (by decide) (by decide) (by decide) (by decide))
  have hr14' : reg fin' .r14 = off (frontBase m) stageOff :=
    (hV'.1 .r14 rfl).trans ((hM'.regs .r14 (.ptr 0 2616) (by decide +kernel)).trans (eval_ptr0 stageOff))
  have hr12' : reg fin' .r12 = (Kraken.Labels.label! "memcpy").toBitVec :=
    (hV'.1 .r12 rfl).trans (hM'.regs .r12 (.label "memcpy") (by decide +kernel))
  have hr13' : reg fin' .r13 = off (frontBase m) inputValueOff :=
    (hV'.1 .r13 rfl).trans ((hM'.regs .r13 (.reg .r13) (by decide +kernel)).trans hr13)
  let E'' := frontEnv m fin' (argRest m) (Host.addrOf (k + b17Offset)).toBitVec
  have hwf'' : E''.WF := frontWfArgs hpre hF'.frame
  have hm'' : Match E'' copyLastS fin' := by
    refine match_ofMachine
      (regions := [(frontBase m, 3816), ((argsRegion m 2).addr, 16)]) (sregions := [3816, 16])
      (known := [(.rsp, .ptr 0 40), (.r14, .ptr 0 2616), (.r12, .label "memcpy")])
      (labels := []) (bounds := []) (aliases := entryArgs)
      ⟨rfl, rfl, trivial⟩ ⟨hF'.frame.fr.rsp_eval, hr14'.trans (eval_ptr0 stageOff).symm, hr12', trivial⟩
      trivial trivial ⟨arg_alias 0, arg_alias 1, trivial⟩
  obtain ⟨h16, hw16⟩ := front_frames.2.2.2.2.2.2.2.2.2.2.2
  refine copy_block (src := stageOff) (dst := runningOff) hp hpre hcp hF' b16_in_code (by decide) front_b16 b16_next hwf'' hm''
    (after_eq front_b16 ▸ h16) (after_eq front_b16 ▸ hw16) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hStage' fun c'' fin'' hM'' hV'' hF'' hRunning hSame' ↦ ?_
  rw [← after_eq front_b16] at hM''
  have hFirst' := claim_of_same hFirst (hSame' firstOff claimBytes (by decide) (by decide) (by decide) (by decide))
  have hSc : reg fin'' .r14 = keccakScratch m := (hV''.1 .r14 rfl).trans
    ((hM''.regs .r14 (.load 1 0 8) (by decide +kernel)).trans (frontLoadArg hpre hF'.frame (i := 0) (by decide)))
  have hR : reg fin'' .r15 = off (frontBase m) runningOff :=
    (hV''.1 .r15 rfl).trans ((hM''.regs .r15 (.ptr 0 152) (by decide +kernel)).trans (eval_ptr0 runningOff))
  exact cont _ ⟨hF''.frame, hF''.transcript, hRunning,
    by change WeightsAt _ (off (keccakScratch m) 0) first; simpa only [off_zero] using hF''.initialWeights,
    ⟨hFirst', hF''.initialWeights, hF''.inputWeights, hF''.inputLen, hF''.spill.log, hF''.spill.instAddr,
      hF''.committedAt, hF''.inputAt⟩, rfl, hF''.transcriptReg,
    (hV''.1 .r13 rfl).trans ((hM''.regs .r13 (.reg .r13) (by decide +kernel)).trans hr13'), hSc, hR⟩

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
