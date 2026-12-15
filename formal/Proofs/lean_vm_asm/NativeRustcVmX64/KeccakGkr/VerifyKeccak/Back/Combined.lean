module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.CombinedAreas
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Layers
public import NativeRustcVm.Tables.Same
public import NativeRustcVm.Arrays.ReadLemmas

/-! Run the combined opening after all twelve layers; return its exact verdict and output. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.KeccakGkr NativeVm.Model
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes weightsBytes weightsOff scratchBytes)
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Transcript (TStateAt off off_zero tstateBytes inRange_off_self)
open NativeRustcVm.Layout (Same)

set_option maxRecDepth 1024

public section

private theorem keep_weights {d d' : DataMem} {p : BitVec 64} {c : KeccakClaimW}
    (hc : WeightsAt d p c) (hs : Same d d' p weightsBytes) : WeightsAt d' p c :=
  ⟨hc.1, NativeRustcVm.Tables.EWsAt.of_same hc.2 hs (by rw [Array.length_toList, hc.1]; decide +kernel)⟩

abbrev SetupSame (m d d' : MachineData) (n : Nat) :=
  NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (frontBase m) n)

section
variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

private theorem args_at_open (hpre : VerifyKeccakPre a s inst values m) (hb : FrontBody m 0 d) : ArgsOk d 3 := by
  have hn := frontNoWrap hpre.1
  have hmap := NativeRustcVm.Transcript.Mapped.keeps (frame_mapped hpre.1 frame_le) hb.fr.kept
  rw [ArgsOk, hb.rsp0]
  refine ⟨mapped_off hmap (o := 8) (by decide), ?_⟩
  unfold NativeRustcVm.NoWrap at hn
  exact Nat.le_trans (Nat.add_le_add_left (show 8 + 8 * 3 ≤ frameSize + 8 by decide) _) hn

private theorem read_open_arg {ret : BitVec 64}
    (hm : Match (frontEnv m d (argRest m) ret) (after b41 argsS) d')
    (hb : FrontBody m 0 d') {i : Nat} {v : Sym} (hi : i < 3)
    (hv : ∀ j < 8, findWrite 0 (8 + 8 * i + j) (after b41 argsS).mem = some (v, j)) :
    stackArg d' i = v.eval (frontEnv m d (argRest m) ret) := by
  unfold stackArg
  rw [hb.rsp0, NativeRustcVm.wordOf_of_wordAt (wordAt_write hm
    (r := 0) (o := 8 + 8 * i) (sz := 3816) (b := frontBase m) rfl (by omega) hv), UInt64.toBitVec_ofBitVec]

/-- Writes in the frame leave all externally allocated transcript bytes untouched. -/
theorem setup_transcript {tr : TState} (hpre : VerifyKeccakPre a s inst values m)
    (hts : TStateAt d.dmem (reg m .rdi) a tr) (hk : Kept d.dmem d'.dmem)
    {n : Nat} (hN : n ≤ frameSize + 8) (hs : SetupSame m d d' n) :
    TStateAt d'.dmem (reg m .rdi) a tr := by
  have hn := frontNoWrap hpre.1
  have hA := outer_areas hpre
  have hT : trArea m ∈ frontWrites m := by simp [keccakWrites]
  have ha : a ∈ outerReads m a inst values := by simp [outerReads]
  have hapT := apart_frame (Areas.apart_stack hA hT) hpre.1.1 frame_le
  have hapA := apart_frame (Apart.symm' (Areas.stack_read hA ha)) hpre.1.1 frame_le
  have ht := (Areas.ok hA (List.mem_append_left _ hT)).2
  have ha' := (Areas.ok hA (List.mem_append_right _ ha)).2
  refine hts.frame hk (fun q hq ↦ ⟨?_, ?_⟩) hs
  · intro htq
    exact NativeRustcVm.Apart.not_inRange hapT ht hn htq (inRange_mono' hq hN)
  · intro haq
    exact NativeRustcVm.Apart.not_inRange hapA ha' hn haq (inRange_mono' hq hN)

omit [Labels] in
/-- Writes in a frame prefix preserve each fully disjoint local. -/
theorem setup_local (hS : StackOk m verifyKeccakStack) {n : Nat}
    (hs : SetupSame m d d' n) {o k : Nat} (h1 : n ≤ o) (h2 : o + k ≤ frameSize + 8) :
    Same d.dmem d'.dmem (off (frontBase m) o) k := by
  apply Same.of_sameOutside hs
  intro j hj hq
  change o + k ≤ 3816 at h2
  have hB := frontNoWrap hS
  unfold NativeRustcVm.NoWrap at hB
  rw [NativeRustcVm.Transcript.off_add] at hq
  have hO : 0 + n ≤ 2 ^ 64 := by omega
  have hJ : o + j < 2 ^ 64 := by omega
  have he := (NativeRustcVm.Transcript.inRange_off_iff (b := frontBase m) (o := 0) (n := n) (j := o + j) hJ hO)
  have hq' := he.mp (by simpa only [off_zero] using hq)
  omega

/-- Frame writes preserve all external regions in the verifier precondition. -/
theorem setup_outer (hpre : VerifyKeccakPre a s inst values m) {n : Nat}
    (hN : n ≤ frameSize + 8) (hs : SetupSame m d d' n)
    {r : Region} (hr : r ∈ frontWrites m ++ outerReads m a inst values) :
    Same d.dmem d'.dmem r.addr r.size := by
  have hA := outer_areas hpre
  have hn := (Areas.ok hA hr).2
  have hp := List.mem_append.mp hr |>.elim (Areas.apart_stack hA)
    (fun hr ↦ Apart.symm' (Areas.stack_read hA hr))
  have h := apart_frame hp hpre.1.1 frame_le
  exact Same.of_sameOutside hs fun _ hj hq ↦
    NativeRustcVm.Apart.not_inRange_add h hn (frontNoWrap hpre.1) hj (inRange_mono' hq hN)

end

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {s tr : TState} {inst values : Array EW}
  {first claim : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}

/-- The placed verifier completes by calling `keccak_open` with the two claims and the batched
input-word evaluation. -/
theorem combined (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hko : ∀ tr first claim weights, Spec (Labels.label NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a tr inst first claim weights) (KeccakOpenPost a tr inst first claim weights))
    (h : LayerCarry m a tr first claim committed inputs 12 d)
    (hfirst : first.point.size = inst.size - 4 + 1)
    (hmod : run s inst values m = (keccakOpen (reg m .rsi).toNat inst first claim committed inputs).run tr) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b41Offset)⟩ := by
  let E := frontEnv m d (argRest m) (Host.addrOf (k + (b41Offset + b41.length))).toBitVec
  have hwf : E.WF := frontWfArgs hpre h.frame
  have hm : Match E argsS d := frontMatchArgs h.frame
  obtain ⟨hmid, hmem⟩ := open_frame
  refine frontBlock hp hpre.1 h.frame b41_in_code (by simp [b41]) front_b41 hwf hm
    (fun _ _ ↦ rfl) (after_eq front_b41 ▸ hmid) (fun w hw ↦ ?_) fun mc hb hmc hpc ↦ ?_
  · rw [← after_eq front_b41] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b41] at hmc
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, h0, h1, h2⟩ := open_args
  have eT : reg mc.data .rdi = reg m .rdi := (hmc.regs .rdi (.reg .rbx) hrdi).trans h.transcriptReg
  have eI : reg mc.data .rsi = reg m .rdx :=
    (hmc.regs .rsi (.load 0 48 8) hrsi).trans (load_of_wordAt h.fixed.instAddr)
  have eL : reg mc.data .rdx = reg m .rsi :=
    (hmc.regs .rdx (.load 0 40 8) hrdx).trans (load_of_wordAt h.fixed.log)
  have eF : reg mc.data .rcx = off (frontBase m) firstOff :=
    (hmc.regs .rcx (.ptr 0 1472) hrcx).trans (eval_ptr0 firstOff)
  have eC : reg mc.data .r8 = off (frontBase m) runningOff :=
    (hmc.regs .r8 (.ptr 0 152) hr8).trans (eval_ptr0 runningOff)
  have eCL : reg mc.data .r9 = off (frontBase m) committedOff :=
    (hmc.regs .r9 (.ptr 0 80) hr9).trans (eval_ptr0 committedOff)
  have eIL : stackArg mc.data 0 = off (frontBase m) inputValueOff :=
    (read_open_arg hmc hb (i := 0) (v := .reg .r13) (by decide) h0).trans h.inputReg
  have eSc : openScratch mc.data = keccakScratch m :=
    (read_open_arg hmc hb (i := 1) (v := .reg .r14) (by decide) h1).trans h.scratchReg
  have eOu : openOut mc.data = keccakOutArg m :=
    (read_open_arg hmc hb (i := 2) (v := .load 1 8 8) (by decide) h2).trans
      (frontLoadArg hpre h.frame (i := 1) (by decide))
  have ew : openWrites mc.data = combinedWs m := by simp only [openWrites, eT, eSc, eOu]; rfl
  have ea : argsRegion mc.data 3 = combinedLocal m 8 24 := by simp only [argsRegion, hb.rsp0]
  have g : CallGeometry (s := s) m mc.data a inst values keccakOpenStack 0 :=
    geom hpre hb (by decide) (by decide +kernel)
  have ⟨hAr, hGot⟩ := combined_areas g
  have hdata := hpre
  obtain ⟨_, _, _, _, _, _, _, _, hiw, _, _, hlog, hlo, hhi, hI, _, _, _, _, _⟩ := hdata
  have hs : SetupSame m d mc.data 32 := by
    simpa only [off_zero, Nat.sub_zero] using frontBlockSame hwf hmc (lo := 0) (hi := 32)
      (by decide) (by decide) (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩)
  have hF := setup_local hpre.1 hs (o := firstOff) (k := claimBytes) (by decide) (by decide)
  have hC := setup_local hpre.1 hs (o := runningOff) (k := claimBytes) (by decide) (by decide)
  have hsc : Same d.dmem mc.data.dmem (keccakScratch m) scratchBytes :=
    setup_outer hpre (by decide) hs (r := scArea m) (List.mem_append_left _ (by simp [keccakWrites]))
  have hip : ptArea m inst ∈ outerReads m a inst values := by simp [outerReads]
  have hwi : inputWindowsRegion ∈ outerReads m a inst values := by simp [outerReads, keccakTables]
  have hIp := (front_read hpre h.frame hip).trans (setup_outer hpre (by decide) hs (List.mem_append_right _ hip))
  have hWi := (front_read hpre h.frame hwi).trans (setup_outer hpre (by decide) hs (List.mem_append_right _ hwi))
  have hWP : (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤ inputWindowsRegion.size := by
    change (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤ 64 * keccakInputWords
    decide +kernel
  have hP : KeccakOpenPre a tr inst first claim inputs.1 mc.data := by
    unfold KeccakOpenPre
    dsimp only
    rw [eT, eI, eL, eF, eC, eCL, eIL, eSc, ew, ea]
    refine ⟨g.stack, args_at_open hpre hb, g.rc, NativeRustcVm.Layout.BytesAt.of_same hiw hWi hWP,
      setup_transcript hpre h.transcript (hmc.kept hwf) (by decide) hs,
      hlog, hlo, hhi, NativeRustcVm.Tables.EWsAt.of_same hI hIp (by rw [Array.length_toList]; rfl),
      claim_of_same h.fixed.initialClaim hF, claim_of_same h.runningClaim hC, hfirst, h.pointLen.trans hfirst,
      keep_weights h.fixed.initialWeights (by simpa only [off_zero] using hsc.sub (o := 0) (k := weightsBytes) (by decide)),
      keep_weights h.runningWeights (hsc.sub (o := weightsOff) (k := weightsBytes) (by decide)),
      h.fixed.inputWeightsLen, ?_, hAr, hGot⟩
    exact NativeRustcVm.Tables.EWsAt.of_same h.fixed.inputWeights
      (hsc.sub (o := inputWeightsOff) (k := 24 * keccakInputWords) (by decide +kernel))
      (by rw [Array.length_toList, h.fixed.inputWeightsLen])
  have eCM : openCommitted mc.data = committed := by
    unfold openCommitted
    rw [eCL]
    exact NativeRustcVm.ewOf_of_ewAt (NativeRustcVm.Layout.EWAt.of_same h.fixed.committedAt
      (setup_local hpre.1 hs (o := committedOff) (k := 24) (by decide) (by decide)) le_rfl)
  have eIM : openInputValue mc.data = inputs.2 := by
    unfold openInputValue
    rw [eIL]
    exact NativeRustcVm.ewOf_of_ewAt (NativeRustcVm.Layout.EWAt.of_same h.fixed.inputAt
      (setup_local hpre.1 hs (o := inputValueOff) (k := 24) (by decide) (by decide)) le_rfl)
  refine call_then hpc (hko tr first claim inputs.1) hP fun st hpc' hsp' hpost ↦ ?_
  unfold KeccakOpenPost at hpost
  dsimp only at hpost
  rw [eCM, eIM, eT, eOu, ew, hlog, ← hmod] at hpost
  obtain ⟨hok, hout, hwr, hsv⟩ := hpost
  have hb' : FrontBody m 8 st.data := frontCallBody g (by decide) (combined_write_cover hpre) hwr hsv hsp'
  let E' := frontEnv m st.data []
  have hwf' : E'.WF := fr_wf0 hb' hpre.1 frame_le
  have hm' : Match E' openReturnS st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hb'.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hpc42 : st.pc = Host.addrOf (k + b42Offset) := by simpa only [b41_next] using hpc'
  refine exec_at (infix_of b42_in_code (by simp [b42]) hp) front_b42 hwf' nofun hpc42 hm'
    fun fin hfin hfinpc ↦ ?_
  obtain ⟨hf, hm, hr⟩ := open_return_frame
  have hb'' := hb'.of_block0 hpre.1 frame_le hfin (after_eq front_b42 ▸ hf) front_slots_le
  have hD := hfin.dmem_eq hwf' (after_eq front_b42 ▸ hm)
  have hAX : reg fin.data .r12 = UnOp.apply .trunc .W32 (reg st.data .rax) :=
    hfin.regs .r12 (.un .trunc .W32 (.reg .rax)) (after_eq front_b42 ▸ hr)
  have hret : (reg fin.data .r12).toNat % 256 = (okWord (run s inst values m).isSome).toNat := by
    unfold OkAl boolRet at hok
    rw [hAX, ← hok]
    simp only [UnOp.apply, ext, BitVec.toNat_setWidth, toNat_low]
    change (reg st.data .rax).toNat % 2 ^ 32 % 2 ^ 64 % 256 = (reg st.data .rax).toNat % 256
    omega
  have hpc44 : fin.pc = Host.addrOf (k + b44Offset) :=
    hfinpc.trans (label_of_infix hp b44_in_code rfl)
  obtain ⟨df, pf⟩ := fin
  simp only at hpc44
  subst pf
  exact finish hp hpre.1 hb'' hret (by rw [hD]; exact hout)

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
