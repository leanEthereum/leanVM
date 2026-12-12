module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.CombinedExec
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.CombinedAreas
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Exit
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerState
public import NativeRustcVm.Tables.Same

/-! Run the combined opening after all twelve layers; return its exact verdict and output. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.KeccakGkr NativeVm.Model
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes weightsBytes weightsOff scratchBytes)
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Transcript (TStateAt off off_zero tstateBytes inRange_off_self)
open NativeRustcVm.Layout (Same)

public section

private theorem keep_claim {d d' : DataMem} {p : BitVec 64} {c : KeccakClaimW}
    (hc : ClaimAt d p c) (hs : Same d d' p claimBytes) : ClaimAt d' p c :=
  ⟨NativeRustcVm.Layout.EWAt.of_same hc.1 hs (by decide),
    NativeRustcVm.Layout.BufEWAt.of_same hc.2.1 (hs.sub (o := 16) (k := 264) (by decide)) (by decide),
    NativeRustcVm.Layout.BufEWAt.of_same hc.2.2 (hs.sub (o := 280) (k := 488) (by decide)) (by decide)⟩

private theorem keep_weights {d d' : DataMem} {p : BitVec 64} {c : KeccakClaimW}
    (hc : WeightsAt d p c) (hs : Same d d' p weightsBytes) : WeightsAt d' p c :=
  ⟨hc.1, NativeRustcVm.Tables.EWsAt.of_same hc.2 hs (by rw [Array.length_toList, hc.1]; decide)⟩

section
variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

private theorem args_at_open (hpre : VerifyKeccakPre a s inst values m) (hb : FrontBody m 0 d) : ArgsOk d 5 := by
  have hn := frontNoWrap hpre.1
  have hmap := NativeRustcVm.Transcript.Mapped.keeps (frame_mapped hpre.1 frame_le) hb.fr.kept
  have hsp := hb.rsp0
  rw [ArgsOk, hsp]
  refine ⟨?_, ?_⟩
  · exact mapped_off hmap (o := 8) (by decide)
  · unfold NativeRustcVm.NoWrap at hn
    exact Nat.le_trans (Nat.add_le_add_left (show 8 + 8 * 5 ≤ frameSize + 8 by decide) _) hn

private theorem read_combined_arg {ret : BitVec 64}
    (hm : Match (frontEnv m d (argRest m) ret) (after b44 argsS) d')
    (hb : FrontBody m 0 d') {i : Nat} {v : Sym} (hi : i < 5)
    (hv : (8 + 8 * i, v) ∈ combinedArgs) :
    stackArg d' i = v.eval (frontEnv m d (argRest m) ret) := by
  unfold stackArg
  rw [hb.rsp0, NativeRustcVm.wordOf_of_wordAt (wordAt_write hm
    (r := 0) (o := 8 + 8 * i) (sz := 2600) (b := frontBase m) rfl (by omega)
    (combined_b44_args _ hv)), UInt64.toBitVec_ofBitVec]

omit [Labels] in
private theorem open_args_model (lo hi : UInt64) : ewArg lo.toBitVec hi.toBitVec = ⟨lo, hi⟩ := by
  simp [ewArg]

private theorem after_open_block {ret : BitVec 64}
    (hwf : (frontEnv m d (argRest m) ret).WF)
    (hm : Match (frontEnv m d (argRest m) ret) (after b44 argsS) d') :
    NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (frontBase m) 48) := by
  simpa only [off_zero, Nat.sub_zero] using frontBlockSame hwf hm (lo := 0) (hi := 48)
    (by decide) (by decide) fun w hw ↦ ⟨(combined_b44_mem w hw).1, Nat.zero_le _, (combined_b44_mem w hw).2⟩

private theorem combined_transcript {tr : TState} (hpre : VerifyKeccakPre a s inst values m)
    (hts : TStateAt d.dmem (reg m .rdi) a tr) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (frontBase m) 48)) :
    TStateAt d'.dmem (reg m .rdi) a tr := by
  have hn := frame_noWrap hpre.1 frame_le
  have hA := outer_areas hpre
  have hT : trArea m ∈ frontWrites m := by simp [keccakWrites]
  have ha : a ∈ outerReads m a inst values := by simp [outerReads]
  have hapT := apart_frame (Areas.apart_stack hA hT) hpre.1.1 frame_le
  have hapA := apart_frame (Apart.symm' (Areas.stack_read hA ha)) hpre.1.1 frame_le
  have ht := (Areas.ok hA (List.mem_append_left _ hT)).2
  have ha' := (Areas.ok hA (List.mem_append_right _ ha)).2
  refine hts.frame hk (fun q hq ↦ ⟨?_, ?_⟩) hs
  · intro htq
    exact NativeRustcVm.Apart.not_inRange hapT ht hn htq (inRange_mono' hq (by decide))
  · intro haq
    exact NativeRustcVm.Apart.not_inRange hapA ha' hn haq (inRange_mono' hq (by decide))

omit [Labels] in
private theorem same_open_local (hS : StackOk m verifyKeccakStack)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (frontBase m) 48))
    {o n : Nat} (h1 : 48 ≤ o) (h2 : o + n ≤ frameSize + 8) : Same d.dmem d'.dmem (off (frontBase m) o) n := by
  apply Same.of_sameOutside hs
  intro j hj hq
  exact off_disj (o := 0) (n := 48) (o' := o) (n' := n) (frontNoWrap hS) (by decide) (by omega)
    (by decide) h2 (Or.inl h1) (by simpa only [off_zero] using hq) (inRange_off_self hj (by
      change o + n ≤ 2600 at h2
      omega))

private theorem same_open_outer (hpre : VerifyKeccakPre a s inst values m)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (frontBase m) 48))
    {r : Region} (hr : r ∈ frontWrites m ++ outerReads m a inst values) :
    Same d.dmem d'.dmem r.addr r.size := by
  have hA := outer_areas hpre
  have hn := (Areas.ok hA hr).2
  have hp := List.mem_append.mp hr |>.elim (Areas.apart_stack hA)
    (fun hr ↦ Apart.symm' (Areas.stack_read hA hr))
  have h := apart_frame hp hpre.1.1 frame_le
  exact Same.of_sameOutside hs fun _ hj hq ↦
    NativeRustcVm.Apart.not_inRange_add h hn (frontNoWrap hpre.1) hj (inRange_mono' hq (by decide))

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
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b44Offset)⟩ := by
  let E := frontEnv m d (argRest m) (Host.addrOf (k + (b44Offset + b44.length))).toBitVec
  have hwf : E.WF := frontWfArgs hpre h.frame
  have hm : Match E argsS d := frontMatchArgs h.frame
  refine frontBlock hp hpre.1 h.frame b44_in_code (by simp [b44]) combined_b44 hwf hm
    (fun _ _ ↦ rfl) combined_b44_frame (fun w hw ↦ ⟨(combined_b44_mem w hw).1,
      Nat.le_trans (combined_b44_mem w hw).2 (by decide)⟩) fun mc hb hmc hpc ↦ ?_
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := combined_b44_regs
  have eT : reg mc.data .rdi = reg m .rdi := (hmc.regs .rdi _ hrdi).trans h.transcriptReg
  have eI : reg mc.data .rsi = reg m .rdx :=
    (hmc.regs .rsi _ hrsi).trans ((load_of_wordAt (r := 0) (o := 80) h.fixed.instAddr).trans
      (UInt64.toBitVec_ofBitVec _))
  have eL : reg mc.data .rdx = reg m .rsi :=
    (hmc.regs .rdx _ hrdx).trans ((load_of_wordAt (r := 0) (o := 64) h.fixed.log).trans
      (UInt64.toBitVec_ofBitVec _))
  have eF : reg mc.data .rcx = off (frontBase m) 1008 :=
    (hmc.regs .rcx _ hrcx).trans (eval_ptr0 1008)
  have eC : reg mc.data .r8 = off (frontBase m) 232 :=
    (hmc.regs .r8 _ hr8).trans (eval_ptr0 232)
  have eCL : reg mc.data .r9 = committed.c0.toBitVec :=
    (hmc.regs .r9 _ hr9).trans (load_of_wordAt (r := 0) (o := 72) h.fixed.committedLo)
  have eCH : stackArg mc.data 0 = committed.c1.toBitVec :=
    (read_combined_arg hmc hb (i := 0) (v := .load 0 88 8) (by decide) (by decide)).trans
      (load_of_wordAt (env := E) (r := 0) (o := 88) h.fixed.committedHi)
  have eIL : stackArg mc.data 1 = inputs.2.c0.toBitVec :=
    (read_combined_arg hmc hb (i := 1) (v := .load 0 96 8) (by decide) (by decide)).trans
      (load_of_wordAt (env := E) (r := 0) (o := 96) h.fixed.inputValueLo)
  have eIH : stackArg mc.data 2 = inputs.2.c1.toBitVec :=
    (read_combined_arg hmc hb (i := 2) (v := .reg .rbp) (by decide) (by decide)).trans h.inputValueHi
  have eSc : openScratch mc.data = keccakScratch m :=
    (read_combined_arg hmc hb (i := 3) (v := .reg .rbx) (by decide) (by decide)).trans (h.scratchReg (by decide))
  have eOu : openOut mc.data = keccakOutArg m :=
    (read_combined_arg hmc hb (i := 4) (v := .load 1 16 8) (by decide) (by decide)).trans
      (frontLoadArg hpre h.frame (i := 2) (by decide))
  have eCM : openCommitted mc.data = committed := by
    unfold openCommitted
    rw [eCL, eCH, open_args_model]
  have eIM : openInputValue mc.data = inputs.2 := by
    unfold openInputValue
    rw [eIL, eIH, open_args_model]
  have ew : openWrites mc.data = combinedWs m := by simp only [openWrites, eT, eSc, eOu]; rfl
  have ea : argsRegion mc.data 5 = combinedLocal m 8 40 := by
    unfold argsRegion
    rw [hb.rsp0]
  have g : CallGeometry (s := s) m mc.data a inst values keccakOpenStack 0 :=
    geom hpre hb (by decide) (by decide)
  have ⟨hAr, hGot⟩ := combined_areas g
  have ⟨_, _, _, _, _, _, hiw, _, _, hlog, hlo, hhi, hI, _, _, _, _, _⟩ := hpre
  have hs := after_open_block hwf hmc
  have hF := same_open_local hpre.1 hs (o := 1008) (n := claimBytes) (by decide) (by decide)
  have hC := same_open_local hpre.1 hs (o := 232) (n := claimBytes) (by decide) (by decide)
  have hsc : Same d.dmem mc.data.dmem (keccakScratch m) scratchBytes :=
    same_open_outer hpre hs (r := scArea m) (List.mem_append_left _ (by simp [keccakWrites]))
  have hip : ptArea m inst ∈ outerReads m a inst values := by simp [outerReads]
  have hwi : inputWindowsRegion ∈ outerReads m a inst values := by simp [outerReads, keccakTables]
  have hIp : Same m.dmem mc.data.dmem (reg m .rdx) (16 * inst.size) :=
    (front_read hpre h.frame hip).trans (same_open_outer hpre hs (List.mem_append_right _ hip))
  have hWi := (front_read hpre h.frame hwi).trans (same_open_outer hpre hs (List.mem_append_right _ hwi))
  have hWP : (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤ inputWindowsRegion.size := by
    change (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤ 64 * keccakInputWords
    decide +kernel
  have hP : KeccakOpenPre a tr inst first claim inputs.1 mc.data := by
    unfold KeccakOpenPre
    dsimp only
    rw [eT, eI, eL, eF, eC, eSc, ew, ea]
    refine ⟨g.stack, args_at_open hpre hb, g.rc, NativeRustcVm.Layout.BytesAt.of_same hiw hWi hWP,
      combined_transcript hpre h.transcript (hmc.kept hwf) hs,
      hlog, hlo, hhi, NativeRustcVm.Tables.EWsAt.of_same hI hIp (by rw [Array.length_toList]),
      keep_claim h.fixed.initialClaim hF, keep_claim h.runningClaim hC, hfirst, h.pointLen.trans hfirst,
      keep_weights h.fixed.initialWeights (by simpa only [off_zero] using hsc.sub (o := 0) (k := weightsBytes) (by decide)),
      keep_weights h.runningWeights (hsc.sub (o := weightsOff) (k := weightsBytes) (by decide)),
      h.fixed.inputWeightsLen, ?_, hAr, hGot⟩
    exact NativeRustcVm.Tables.EWsAt.of_same h.fixed.inputWeights
      (hsc.sub (o := 143104) (k := 16 * keccakInputWords) (by decide))
      (by rw [Array.length_toList, h.fixed.inputWeightsLen])
  refine call_then hpc (hko tr first claim inputs.1) hP fun st hpc' hsp' hpost ↦ ?_
  unfold KeccakOpenPost at hpost
  dsimp only at hpost
  rw [eCM, eIM, eT, eOu, ew, hlog, ← hmod] at hpost
  obtain ⟨hok, hout, hwr, hsv⟩ := hpost
  have hb' : FrontBody m 8 st.data := frontCallBody g (by decide) (combined_write_cover hpre) hwr hsv hsp'
  let E' := frontEnv m st.data []
  have hwf' : E'.WF := fr_wf0 hb' hpre.1 frame_le
  have hm' : Match E' openRetS st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hb'.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hpc45 : st.pc = Host.addrOf (k + b45Offset) := by simpa only [b44_next] using hpc'
  refine exec_at (infix_of b45_in_code (by simp [b45]) hp) combined_b45 hwf' nofun hpc45 hm'
    fun fin hfin hfinpc ↦ ?_
  have hb'' := hb'.of_block0 hpre.1 frame_le hfin combined_b45_frame front_slots_le
  have hD := hfin.dmem_eq hwf' rfl
  have hAX : reg fin.data .r14 = UnOp.apply .trunc .W32 (reg st.data .rax) :=
    hfin.regs .r14 _ (show (after b45 openRetS).reg .r14 = some (.un .trunc .W32 (.reg .rax)) from rfl)
  have hret : (reg fin.data .r14).toNat % 256 = (okWord (run s inst values m).isSome).toNat := by
    unfold OkAl boolRet at hok
    rw [hAX, ← hok]
    simp only [UnOp.apply, ext, BitVec.toNat_setWidth, toNat_low]
    change (reg st.data .rax).toNat % 2 ^ 32 % 2 ^ 64 % 256 = (reg st.data .rax).toNat % 256
    omega
  have hpc47 : fin.pc = Host.addrOf (k + b47Offset) :=
    hfinpc.trans (label_of_infix hp b47_in_code rfl)
  obtain ⟨df, pf⟩ := fin
  simp only at hpc47
  subst pf
  exact finish hp hpre.1 hb'' hret (by rw [hD]; exact hout)

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
