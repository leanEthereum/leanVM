module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimState
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! Read the segment challenge and commitment before building the first claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt WordAt EWAt)
open NativeRustcVm.KeccakGkr (scratchBytes wordWeightsOff)
open NativeRustcVm.Transcript (off off_add TStateAt OptEWAt)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev ReadSpec [Host] := ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
  (ReadScalarPre a s) (ReadScalarPost a s)

abbrev batchLocals : List (Nat × Nat) := [(logOff, 8), (instOff, 8), (outputValueOff, 24), (inputValueOff, 24)]
abbrev batchRegs : List Reg64 := [.rbx, .rbp, .r14, .r15, .r12]

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s tr : TState} {inst values ow : Array EW}
  {ov : EW} {inputs : Array EW × EW} {d : MachineData} {Q : MachineState → Prop}

omit [Host] in
/-- Preserve a local slice whose bytes are outside all writes of the symbolic block. -/
theorem block_local_same [Labels] {d' : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {T : SState} (hwf : (frontEnv m d rs ret).WF) (hm : Match (frontEnv m d rs ret) T d')
    (hin : writesIn T = true) {j n : Nat} (hn : j + n ≤ frameSize + 8)
    (hmiss : ∀ i ∈ List.range n, ∀ w ∈ T.mem, w.r = 0 → w.off + w.n ≤ j + i ∨ j + i < w.off) :
    Same d.dmem d'.dmem (off (frontBase m) j) n := by
  intro i hi
  rw [off_add]
  exact hm.get?_mem0 hwf (not_written0 hwf hm hin (by omega) (hmiss i (List.mem_range.mpr hi)))

omit [Host] in
theorem Batched.keep {d' : MachineData} {tr' : TState} (h : Batched m a tr ow ov inputs d)
    (hb : FrontBody m bodyOff d') (ht : TStateAt d'.dmem (reg m .rdi) a tr')
    (hl : ∀ p ∈ batchLocals, Same d.dmem d'.dmem (off (frontBase m) p.1) p.2)
    (hsc : Same d.dmem d'.dmem (keccakScratch m) scratchBytes)
    (hr : ∀ r ∈ batchRegs, reg d' r = reg d r) : Batched m a tr' ow ov inputs d' := by
  refine ⟨hb, ht, ⟨NativeRustcVm.Layout.WordAt.of_same h.spill.log (hl (logOff, 8) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.spill.instAddr (hl (instOff, 8) (by native_decide)) le_rfl⟩,
    NativeRustcVm.Tables.EWsAt.of_same h.outWeights (hsc.sub (o := wordWeightsOff) (k := 24 * keccakOutputWords) (by native_decide)) ?_, h.outLen,
    NativeRustcVm.Tables.EWsAt.of_same h.inWeights (hsc.sub (o := inputWeightsOff) (k := 24 * keccakInputWords) (by native_decide)) ?_, h.inLen,
    NativeRustcVm.Layout.EWAt.of_same h.outValue (hl (outputValueOff, 24) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.inValue (hl (inputValueOff, 24) (by native_decide)) le_rfl,
    (hr .rbx (by simp [batchRegs])).trans h.transcriptReg, (hr .rbp (by simp [batchRegs])).trans h.kernelReg,
    (hr .r14 (by simp [batchRegs])).trans h.scratchReg, (hr .r15 (by simp [batchRegs])).trans h.scratchCopy,
    (hr .r12 (by simp [batchRegs])).trans h.inputReg⟩
  · rw [Array.length_toList, h.outLen]
  · rw [Array.length_toList, h.inLen]

omit [Host] in
theorem batch_tape_scratch [Labels] {d' : MachineData} {S o j n : Nat}
    (g : CallGeometry (s := s) m d a inst values S o) (hw : Writes d d' S [fLocal m j n, tRegion m])
    (hj : o + 8 ≤ j) (hn : j + n ≤ frameSize + 8) (hp : 0 < n) :
    Same d.dmem d'.dmem (keccakScratch m) scratchBytes := by
  have hA := outer_areas g.outer
  have hsc := extOk g (.inl scratch_mem)
  refine callSame g (r := sRegion m) hw hsc.2 (Apart.symm' (extStack g (.inl scratch_mem))) ?_
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(localOk g hj hn hp).2, within_apart (within_self (sRegion m)) (g.localRegion hj hn hp).1
      (Areas.apart_stack hA scratch_mem)⟩
  · exact ⟨(extOk g (.inl transcript_mem)).2, Apart.symm'
      (List.rel_of_pairwise_cons hA.2.1.tail (by simp [sRegion]))⟩

private theorem batched_after_tape {c d' : MachineData} {S j n bound : Nat} {tr' : TState}
    (g : CallGeometry (s := s) m c a inst values S callOff) (h : Batched m a tr ow ov inputs d)
    (hb : FrontBody m bodyOff d') (ht : TStateAt d'.dmem (reg m .rdi) a tr')
    (hs : SetupSame m d c bound) (hbound : bound ≤ frameSize + 8)
    (hw : Writes c d' S [fLocal m j n, tRegion m])
    (hj : bodyOff ≤ j) (hend : j + n ≤ frameSize + 8) (hn : 0 < n)
    (hl : ∀ p ∈ batchLocals, Same d.dmem c.dmem (off (frontBase m) p.1) p.2)
    (hap : ∀ p ∈ batchLocals, p.1 + p.2 ≤ j ∨ j + n ≤ p.1)
    (hr : ∀ r ∈ batchRegs, reg d' r = reg d r) : Batched m a tr' ow ov inputs d' := by
  refine h.keep hb ht (fun p hp ↦ ?_) ((setup_outer g.outer hbound hs (List.mem_append_left _ scratch_mem)).trans
    (batch_tape_scratch g hw hj hend hn)) hr
  have hh : bodyOff ≤ p.1 ∧ p.1 + p.2 ≤ frameSize + 8 ∧ 0 < p.2 := by
    simp only [batchLocals, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> native_decide
  exact (hl p hp).trans (tape_preserve_local g hw hh.1 hj hh.2.1 hend hh.2.2 hn (hap p hp))

/-- The placed segment sample stores one EW without changing either dot result. -/
theorem sample_segment (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hsc : SampleSpec) (h : Batched m a tr ow ov inputs d)
    (cont : ∀ d' next seg, (sampleChallenges keccakSegmentBits).run tr = some (seg, next) →
      seg.size = keccakSegmentBits → EWsAt d'.dmem (off (frontBase m) segmentOff) seg.toList →
      Batched m a next ow ov inputs d' → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b8Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.2.1
  refine frontBlock hp hpre.1 h.frame b7_in_code (by native_decide) front_b7 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b7_next]) (after_eq front_b7 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b7] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b7] at hm
  have g : CallGeometry (s := s) m st.data a inst values sampleChallengesStack callOff := geom hpre hb (by native_decide) (by native_decide)
  have hdi := (hm.regs .rdi (.reg .rbx) (by native_decide)).trans h.transcriptReg
  have hsi := (hm.regs .rsi (.ptr 0 56) (by native_decide)).trans (eval_ptr0 segmentOff)
  have hdx : (reg st.data .rdx).toNat = keccakSegmentBits := by
    rw [matchedReg hm (r := .rdx) (v := .lit 1) (by native_decide)]; rfl
  have hs := block_prefix hwf hm hmem (by native_decide)
  have ht := setup_transcript hpre h.transcript (hm.kept hwf) (by decide : 80 ≤ frameSize + 8) hs
  rw [b7_next] at hpc
  refine sample_local g hsc hpc hdi hsi hdx ht (by native_decide) (by native_decide) (by native_decide)
    fun fin seg next hpc' hrun hf ht' hseg hw hsv ↦ ?_
  have hv := batched_after_tape g h hf ht' hs (by native_decide) hw (by native_decide) (by native_decide) (by native_decide)
    (fun p hp ↦ by
      simp only [batchLocals, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact block_local_same hwf hm (by native_decide) (by native_decide) (by native_decide))
    (fun p hp ↦ by
      simp only [batchLocals, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> native_decide)
    (fun r hr ↦ (hsv.1 r ((by decide : ∀ r ∈ batchRegs, calleeSaved r = true) r hr)).trans
      (keeps_reg hm (by native_decide) hr))
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ next seg hrun (sample_size hrun) hseg hv

/-- The exact scalar reader either rejects or leaves its three-limb value in the option. -/
theorem read_committed (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hrs : ReadSpec) (h : Batched m a tr ow ov inputs d)
    {seg : Array EW} (hl : seg.size = keccakSegmentBits) (hseg : EWsAt d.dmem (off (frontBase m) segmentOff) seg.toList)
    (hfail : ∀ d', FrontBody m bodyOff d' → readScalar.run tr = none →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b42Offset)⟩)
    (cont : ∀ d' next c, readScalar.run tr = some (c, next) →
      Batched m a next ow ov inputs d' → EWsAt d'.dmem (off (frontBase m) segmentOff) seg.toList →
      EWAt d'.dmem (off (frontBase m) (runningOff + 8)) c →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b9Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.2.2.1
  refine frontBlock hp hpre.1 h.frame b8_in_code (by native_decide) front_b8 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b8_next]) (after_eq front_b8 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b8] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b8] at hm
  have g : CallGeometry (s := s) m st.data a inst values readScalarStack callOff := geom hpre hb (by native_decide) (by native_decide)
  have hdi : reg st.data .rdi = off (frontBase m) runningOff :=
    (hm.regs .rdi (.ptr 0 176) (by native_decide)).trans (eval_ptr0 runningOff)
  have hsi : reg st.data .rsi = reg m .rdi := (hm.regs .rsi (.reg .rbx) (by native_decide)).trans h.transcriptReg
  have hs := block_prefix hwf hm hmem (by native_decide)
  have ht := setup_transcript hpre h.transcript (hm.kept hwf) (by decide : 40 ≤ frameSize + 8) hs
  have hP : ReadScalarPre a tr st.data := by
    unfold ReadScalarPre
    rw [hdi, hsi]
    exact ⟨g.stack, g.rc, ht, tapeOk g, tapeOut g (j := runningOff) (k := 32) (by native_decide) (by native_decide) (by native_decide),
      tapeOutGot g (by native_decide) (by native_decide) (by native_decide)⟩
  rw [b8_next] at hpc
  refine call_then hpc (hrs a tr) hP fun fin hpc' hsp hpost ↦ ?_
  unfold ReadScalarPost at hpost
  rw [hdi, hsi] at hpost
  obtain ⟨hc, ht', hW, hsv⟩ := hpost
  have hw := tape_writes (r := fLocal m runningOff 32) hW
  have hf := frontCallBody g (by native_decide) (tape_cover_local hpre (j := runningOff) (n := 32) (by native_decide)) hw hsv hsp
  have hs' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hf hpre.1 frame_le
  refine exec_at (infix_of b9_in_code (by native_decide) hp) front_b9 hs' nofun hpc'
    (frontMatchBody hf) fun fin' hm' hc' ↦ ?_
  have hf' : FrontBody m bodyOff fin'.data := hf.of_read hs' hm' (by native_decide) front_slots_le (by native_decide)
  have hd : fin'.data.dmem = fin.data.dmem := hm'.dmem_eq hs' (by native_decide)
  cases e : readScalar.run tr with
  | none =>
    rw [e] at hc
    have hl := load4_of_tag (env := frontEnv m fin.data []) (r := 0) (o := runningOff) (Or.inl rfl) hc
    change (frameEnv m fin.data frameSize [] (fun _ ↦ 0) 0).load 0 176 4 = 0#64 at hl
    have hl' := label_of_infix hp b42_in_code rfl
    have htest : (SBool.not (.cmp .eq .W32 (.load 0 176 4) (.lit 1))).eval (frontEnv m fin.data []) = true := by
      change (!(low .W32 ((frameEnv m fin.data frameSize []).load 0 176 4) == 1#32)) = true
      rw [hl]
      native_decide
    have he : fin'.pc = Host.addrOf (k + b42Offset) := by simpa only [PcOk, htest, ↓reduceIte, hl'] using hc'
    show Eventually (step1 Host.exe) Q ⟨fin'.data, fin'.pc⟩
    rw [he]
    exact hfail _ hf' e
  | some p =>
    rcases p with ⟨c, next⟩
    rw [e] at hc ht'
    have hl' := load4_of_tag (env := frontEnv m fin.data []) (r := 0) (o := runningOff) (Or.inr rfl) hc.1
    change (frameEnv m fin.data frameSize [] (fun _ ↦ 0) 0).load 0 176 4 = 1#64 at hl'
    have htest : (SBool.not (.cmp .eq .W32 (.load 0 176 4) (.lit 1))).eval (frontEnv m fin.data []) = false := by
      change (!(low .W32 ((frameEnv m fin.data frameSize []).load 0 176 4) == 1#32)) = false
      rw [hl']
      native_decide
    have he : fin'.pc = Host.addrOf (k + b10Offset) := by
      simpa only [PcOk, htest, Bool.false_eq_true, ite_false, Nat.add_assoc, b9_next] using hc'
    have hv := batched_after_tape g h hf (ht' c next rfl) hs (by native_decide) hw (by native_decide) (by native_decide) (by native_decide)
      (fun p hp ↦ by
        simp only [batchLocals, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact setup_local hpre.1 hs (by native_decide) (by native_decide))
      (fun p hp ↦ by
        simp only [batchLocals, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> native_decide)
      (fun r hr ↦ (hsv.1 r ((by decide : ∀ r ∈ batchRegs, calleeSaved r = true) r hr)).trans
          (keeps_reg hm (by native_decide) hr))
    have hseg' := NativeRustcVm.Tables.EWsAt.of_same hseg
      ((setup_local hpre.1 hs (o := segmentOff) (k := 24) (by native_decide) (by native_decide)).trans
        (tape_preserve_local g hw (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)))
      (by rw [Array.length_toList, hl]; native_decide)
    have hv' := hv.keep hf' (hd ▸ hv.transcript) (by rw [hd]; exact fun _ _ _ _ ↦ rfl)
      (by rw [hd]; exact fun _ _ ↦ rfl) (fun r hr ↦ keeps_reg hm' (by native_decide) hr)
    show Eventually (step1 Host.exe) Q ⟨fin'.data, fin'.pc⟩
    rw [he]
    exact cont _ next c e hv' (hd ▸ hseg') (by rw [hd]; simpa only [NativeRustcVm.Transcript.off_off] using hc.2)

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
