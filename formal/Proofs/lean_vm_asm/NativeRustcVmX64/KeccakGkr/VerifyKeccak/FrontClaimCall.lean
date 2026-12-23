module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimMemory
public import Bridge.NativeRustcVmX64.Code.Vm.FirstClaim.Names
public import NativeVm.Math.Keccak.FirstClaim

/-! Build the actual seven data arguments for `first_claim` and check its option tag. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt WordAt EWAt)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes weightsBytes scratchBytes wordWeightsOff)
open NativeRustcVm.Transcript (off off_add TStateAt tstateBytes)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev FirstSpec [Host] := ∀ inst seg ow, Spec (Labels.label NativeRustcVmX64.Vm.FirstClaim.entryLabel)
  (FirstClaimPre inst seg ow) (FirstClaimPost inst seg ow)

/-- Values live across the three payload copies. The initial weights already reside in scratch. -/
structure CopyCore (m : MachineData) (a : Region) (tr : TState) (first : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  committedAt : EWAt d.dmem (off (frontBase m) committedOff) committed
  inputAt : EWAt d.dmem (off (frontBase m) inputValueOff) inputs.2
  inputWeights : EWsAt d.dmem (off (keccakScratch m) inputWeightsOff) inputs.1.toList
  inputLen : inputs.1.size = keccakInputWords
  initialWeights : WeightsAt d.dmem (keccakScratch m) first
  transcriptReg : reg d .rbx = reg m .rdi

end

public section

variable [Host] {k : Nat} {m d d' : MachineData} {a : Region} {s tr : TState}
  {inst values seg ow : Array EW} {ov committed : EW} {inputs : Array EW × EW}
  {Q : MachineState → Prop}

private theorem first_arg {c : MachineData} {ret : BitVec 64}
    (hm : Match (frontEnv m d [] ret) (after b10 bodyS) c) (hb : FrontBody m 16 c)
    {i : Nat} (hi : i < 2) {v : Sym}
    (hw : ∀ j < 8, findWrite 0 (24 + 8 * i + j) (after b10 bodyS).mem = some (v, j)) :
    stackArg c i = v.eval (frontEnv m d [] ret) := by
  have hr := hb.fr.sp
  unfold stackArg
  rw [hr, off_add, show 16 + (8 + 8 * i) = 24 + 8 * i by omega,
    NativeRustcVm.wordOf_of_wordAt (wordAt_write hm
      (r := 0) (o := 24 + 8 * i) (sz := 3672) (b := frontBase m) rfl (by omega) hw), UInt64.toBitVec_ofBitVec]

omit [Host] in
private theorem claim_args {c : MachineData} (h : StackOk m verifyKeccakStack) (hb : FrontBody m 16 c) :
    ArgsOk c 2 ∧ argsRegion c 2 = fLocal m 24 16 := by
  have hn := frontNoWrap h
  have hmap := NativeRustcVm.Transcript.Mapped.keeps (frame_mapped h frame_le) hb.fr.kept
  have e : argsRegion c 2 = fLocal m 24 16 := by
    unfold argsRegion
    rw [hb.fr.sp]
    change (⟨off (frontBase m) 16 + BitVec.ofNat 64 8, 16⟩ : Region) = _
    rw [off_add]
  refine ⟨?_, e⟩
  unfold ArgsOk
  rw [hb.fr.sp]
  change NativeRustcVm.Mapped c.dmem (off (frontBase m) 16 + BitVec.ofNat 64 8) 16 ∧ _
  refine ⟨by rw [off_add]; exact mapped_off hmap (o := 24) (by native_decide), ?_⟩
  have hN : (stackBelow m frameSize).toNat + 3672 ≤ 2 ^ 64 := hn
  rw [NativeRustcVm.Transcript.toNat_off (by omega)]
  omega

private theorem claim_keep_local {c : MachineData} {j n : Nat}
    (g : CallGeometry (s := s) m c a inst values firstClaimStack 16)
    (hw : Writes c d' firstClaimStack (claimWrites m))
    (hj : 24 ≤ j) (hn : j + n ≤ runningOff) (hp : 0 < n) :
    Same c.dmem d'.dmem (off (frontBase m) j) n := by
  have hN : j + n ≤ frameSize + 8 := hn.trans (by native_decide)
  have hL := g.localRegion hj hN hp
  refine callSame g (r := fLocal m j n) hw (localOk g hj hN hp).2 (Apart.symm' hL.2) ?_
  intro r hr
  simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(localOk g (j := runningOff) (k := 8 + claimBytes) (by native_decide) (by native_decide) (by native_decide)).2,
      batchLocalApart g.outer.1 hN (by native_decide) hp (by native_decide) (.inl hn)⟩
  · exact ⟨(within_ok firstWithin (extOk g (.inl scratch_mem))).2,
      within_apart (within_self _) firstWithin (localOuterApart g.outer (by omega) hN (.inl scratch_mem))⟩

private theorem claim_keep_input {c : MachineData}
    (g : CallGeometry (s := s) m c a inst values firstClaimStack 16)
    (hw : Writes c d' firstClaimStack (claimWrites m)) :
    Same c.dmem d'.dmem (off (keccakScratch m) inputWeightsOff) (24 * keccakInputWords) := by
  have hi := scratchWithin g.outer (i := inputWeightsOff) (k := 24 * keccakInputWords) (by native_decide) (by native_decide)
  have hA := within_apart (within_self (stackRegion c firstClaimStack)) hi (extStack g (.inl scratch_mem))
  refine callSame g (r := scratchSlice m inputWeightsOff (24 * keccakInputWords)) hw (within_ok hi (extOk g (.inl scratch_mem))).2
    (Apart.symm' hA) ?_
  intro r hr
  simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(localOk g (j := runningOff) (k := 8 + claimBytes) (by native_decide) (by native_decide) (by native_decide)).2,
      Apart.symm' (within_apart (within_self (claimResult m)) hi
        (localOuterApart g.outer (by native_decide) (by native_decide) (.inl scratch_mem)))⟩
  · exact ⟨(within_ok firstWithin (extOk g (.inl scratch_mem))).2,
      by simpa only [scratchSlice, NativeRustcVm.Transcript.off_zero] using
        scratchApart g.outer (i := inputWeightsOff) (j := 0) (k := 24 * keccakInputWords) (l := weightsBytes)
          (by native_decide) (by native_decide) (by native_decide)⟩

set_option maxHeartbeats 800000 in
/-- `first_claim` creates the initial model claim, preserving the inputs for the final opening. -/
theorem first_call (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hfc : FirstSpec)
    (h : Batched m a tr ow ov inputs d) (hl : seg.size = keccakSegmentBits)
    (hseg : EWsAt d.dmem (off (frontBase m) segmentOff) seg.toList)
    (hc : EWAt d.dmem (off (frontBase m) (runningOff + 8)) committed)
    (cont : ∀ d', let c := keccakFirstClaim inst seg (keccakOutputWeights ow, ov) committed
      CopyCore m a tr c committed inputs d' → ClaimAt d'.dmem (off (frontBase m) (runningOff + 8)) c →
      reg d' .r12 = off (frontBase m) inputValueOff → reg d' .r15 = keccakScratch m → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b10Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b11Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.2.2.2.1
  refine frontBlock hp hpre.1 h.frame b10_in_code (by native_decide) front_b10 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b10_next]) (after_eq front_b10 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b10] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b10] at hm
  have g : CallGeometry (s := s) m st.data a inst values firstClaimStack 16 := geom hpre hb (by native_decide) (by native_decide)
  have hdi : reg st.data .rdi = off (frontBase m) runningOff :=
    (hm.regs .rdi (.ptr 0 176) (by native_decide)).trans (eval_ptr0 runningOff)
  have hsi : reg st.data .rsi = reg m .rdx :=
    (hm.regs .rsi (.load 0 48 8) (by native_decide)).trans (load_of_wordAt h.spill.instAddr)
  have hdx : reg st.data .rdx = reg m .rsi :=
    (hm.regs .rdx (.load 0 40 8) (by native_decide)).trans (load_of_wordAt h.spill.log)
  have hcx : reg st.data .rcx = off (frontBase m) segmentOff :=
    (hm.regs .rcx (.ptr 0 56) (by native_decide)).trans (eval_ptr0 segmentOff)
  have h8 : reg st.data .r8 = (wordEqRegion m).addr := (hm.regs .r8 (.reg .rbp) (by native_decide)).trans h.kernelReg
  have h9 : reg st.data .r9 = off (frontBase m) outputValueOff :=
    (hm.regs .r9 (.ptr 0 104) (by native_decide)).trans (eval_ptr0 outputValueOff)
  have h0 : stackArg st.data 0 = off (frontBase m) committedOff :=
    (first_arg hm hb (i := 0) (v := .ptr 0 80) (by native_decide) (by native_decide)).trans (eval_ptr0 committedOff)
  have h1 : firstWeights st.data = keccakScratch m :=
    (first_arg hm hb (i := 1) (v := .reg .r14) (by native_decide) (by native_decide)).trans h.scratchReg
  have hs := block_prefix hwf hm hmem (by native_decide)
  have hcs : EWAt st.data.dmem (off (frontBase m) committedOff) committed := by
    rw [NativeRustcVm.Transcript.ewAt_iff] at hc ⊢
    obtain ⟨hl0, hl1, hl2⟩ := hc
    rw [NativeRustcVm.Transcript.off_off] at hl1 hl2
    have limb {i j : Nat} {w : UInt64} (h : WordAt d.dmem (off (frontBase m) j) w)
        (hi : i + 8 ≤ 3672)
        (hw : ∀ l < 8, findWrite 0 (i + l) (after b10 bodyS).mem = some (.load 0 j 8, l)) :
        WordAt st.data.dmem (off (frontBase m) i) w := by
      have he := load_of_wordAt (env := E) (r := 0) h
      have hW := wordAt_write hm (r := 0) (o := i) (sz := 3672) (b := frontBase m) rfl hi hw
      change WordAt st.data.dmem (off (frontBase m) i) (UInt64.ofBitVec (E.load 0 j 8)) at hW
      rwa [he, UInt64.ofBitVec_toBitVec] at hW
    rw [NativeRustcVm.Transcript.off_off, NativeRustcVm.Transcript.off_off]
    exact ⟨limb hl0 (by native_decide) (by native_decide), limb hl1 (by native_decide) (by native_decide),
      limb hl2 (by native_decide) (by native_decide)⟩
  have hO := NativeRustcVm.Layout.EWAt.of_same h.outValue
    (setup_local hpre.1 hs (o := outputValueOff) (k := 24) (by native_decide) (by native_decide)) le_rfl
  have hd0 := hpre
  obtain ⟨_, _, _, _, _, _, _, how, _, _, _, hlog, hlo, hhi, hI, _, _, _, _, _⟩ := hd0
  have hi : claimInst m inst ∈ outerReads m a inst values := by simp [claimInst, outerReads]
  have hiw : outputWindowsRegion ∈ outerReads m a inst values := by simp [outerReads, keccakTables]
  have hS : Same d.dmem st.data.dmem (keccakScratch m) scratchBytes :=
    setup_outer hpre (by native_decide) hs (List.mem_append_left _ scratch_mem)
  have ⟨hArgs, hArgsEq⟩ := claim_args hpre.1 hb
  have ⟨hAreas, hGot⟩ := claimAreas g
  have hP : FirstClaimPre inst seg ow st.data := by
    unfold FirstClaimPre
    dsimp only
    rw [hdi, hsi, hdx, hcx, h8, h9, h0, h1, hArgsEq]
    exact ⟨g.stack, hArgs, NativeRustcVm.Layout.BytesAt.of_same how (front_read hpre hb hiw)
        (by change _ ≤ 64 * keccakOutputWords; native_decide), hlog, hlo, hhi,
      NativeRustcVm.Tables.EWsAt.of_same hI (front_read hpre hb hi) (by rw [Array.length_toList]; rfl),
      hl, NativeRustcVm.Tables.EWsAt.of_same hseg (block_local_same hwf hm (by native_decide)
        (j := segmentOff) (n := 24) (by native_decide) (by native_decide)) (by rw [Array.length_toList, hl]; native_decide),
      h.outLen, NativeRustcVm.Tables.EWsAt.of_same h.outWeights (hS.sub (o := wordWeightsOff) (k := 24 * keccakOutputWords) (by native_decide))
        (by rw [Array.length_toList, h.outLen]), hAreas, hGot⟩
  have hcomm : firstCommitted st.data = committed := by
    unfold firstCommitted
    rw [h0]
    exact NativeRustcVm.ewOf_of_ewAt hcs
  have hout : firstOutputValue st.data = ov := by
    unfold firstOutputValue
    rw [h9]
    exact NativeRustcVm.ewOf_of_ewAt hO
  rw [b10_next] at hpc
  refine call_then hpc (hfc inst seg ow) hP fun fin hpc' hsp hpost ↦ ?_
  unfold FirstClaimPost at hpost
  dsimp only at hpost
  rw [hcomm, hout, h1, hdi] at hpost
  obtain ⟨htag, hclaim, hweights, hW, hsv⟩ := hpost
  have hf := claimCallBody g hW hsv hsp
  have ht := setup_transcript hpre h.transcript (hm.kept hwf) (by decide : 104 ≤ frameSize + 8) hs
  have ht' := tapeKeep g ht hsv hW (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(localOk g (j := runningOff) (k := 8 + claimBytes) (by native_decide) (by native_decide) (by native_decide)).2,
        localOuterApart hpre (by native_decide) (by native_decide) (.inl transcript_mem),
        localOuterApart hpre (by native_decide) (by native_decide) (.inr proof_mem)⟩
    · have hA := outer_areas hpre
      exact ⟨(within_ok firstWithin (extOk g (.inl scratch_mem))).2,
        within_apart firstWithin (within_self (tRegion m))
          (Apart.symm' (List.rel_of_pairwise_cons hA.2.1.tail (by simp [sRegion]))),
        within_apart firstWithin (within_self a) (Areas.apart_read hA scratch_mem proof_mem)⟩)
  have hspills := spillSame h.spill (d' := fin.data) fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact
      (block_local_same hwf hm (by native_decide) (by native_decide) (by native_decide)).trans
        (claim_keep_local g hW (by native_decide) (by native_decide) (by native_decide))
  have hcomm' := NativeRustcVm.Layout.EWAt.of_same hcs
    (claim_keep_local g hW (j := committedOff) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have hinput := NativeRustcVm.Layout.EWAt.of_same h.inValue
    ((setup_local hpre.1 hs (o := inputValueOff) (k := 24) (by native_decide) (by native_decide)).trans
      (claim_keep_local g hW (by native_decide) (by native_decide) (by native_decide))) le_rfl
  have hIw := NativeRustcVm.Tables.EWsAt.of_same h.inWeights
    ((hS.sub (o := inputWeightsOff) (k := 24 * keccakInputWords) (by native_decide)).trans (claim_keep_input g hW))
    (by rw [Array.length_toList, h.inLen])
  let E' := frontEnv m fin.data []
  have hwf' : E'.WF := fr_wf0 hf hpre.1 frame_le
  have hm' : Match E' firstReturnS fin.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hf.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b11_in_code (by native_decide) hp) front_b11 hwf' nofun hpc' hm'
    fun fin' mfin hpc'' ↦ ?_
  obtain ⟨hF, hmem'⟩ := front_frames.2.2.2.2.2.2.1
  have hf' := hf.of_read hwf' mfin (after_eq front_b11 ▸ hF) front_slots_le (after_eq front_b11 ▸ hmem')
  have hD : fin'.data.dmem = fin.data.dmem := mfin.dmem_eq hwf' (after_eq front_b11 ▸ hmem')
  have hl' := load1_of_tag (env := E') (r := 0) (o := runningOff) (Or.inr rfl) htag
  have hTest : (SBool.cmp .eq .W8 (.load 0 176 1) (.lit 0)).eval E' = false := by
    change (low .W8 (E'.load 0 176 1) == 0#8) = false
    change E'.load 0 176 1 = 1#64 at hl'
    rw [hl']
    native_decide
  have he : fin'.pc = Host.addrOf (k + b12Offset) := by
    simpa only [PcOk, hTest, Bool.false_eq_true, ite_false, Nat.add_assoc, b11_next] using hpc''
  have hr (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r12, .r15]) : reg fin'.data r = reg d r :=
    (keeps_reg mfin (by native_decide) hr).trans ((hsv.1 r cr).trans (keeps_reg hm (by native_decide) hr))
  show Eventually (step1 Host.exe) Q ⟨fin'.data, fin'.pc⟩
  rw [he]
  refine cont _ ⟨hf', hD ▸ ht', ⟨hD ▸ hspills.log, hD ▸ hspills.instAddr⟩,
    hD ▸ hcomm', hD ▸ hinput, hD ▸ hIw, h.inLen, hD ▸ hweights,
    (hr .rbx rfl (by simp)).trans h.transcriptReg⟩ ?_ ((hr .r12 rfl (by simp)).trans h.inputReg)
      ((hr .r15 rfl (by simp)).trans h.scratchCopy)
  rw [hD]
  simpa only [NativeRustcVm.Transcript.off_off] using hclaim

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
