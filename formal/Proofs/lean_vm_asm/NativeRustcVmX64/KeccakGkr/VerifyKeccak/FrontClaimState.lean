module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontBatch

/-! The two cubic dot calls leave their values, equality weights and transcript for the first claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt EWAt)
open NativeRustcVm.KeccakGkr (wordWeightsOff)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev outBatch (w : Array EW) := batchSlice w 0 keccakOutputWords
abbrev inBatch (w : Array EW) := batchSlice w keccakOutputWords keccakInputWords
abbrev outDot (w values : Array EW) := dot (outBatch w) (batchSlice values keccakOut keccakOutputWords)
abbrev inDot (w values : Array EW) := dot (inBatch w) (batchSlice values keccakInw keccakInputWords)

structure Batched (m : MachineData) (a : Region) (tr : TState) (ow : Array EW)
    (ov : EW) (inputs : Array EW × EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  outWeights : EWsAt d.dmem (wordEqRegion m).addr ow.toList
  outLen : ow.size = keccakOutputWords
  inWeights : EWsAt d.dmem (off (keccakScratch m) inputWeightsOff) inputs.1.toList
  inLen : inputs.1.size = keccakInputWords
  outValue : EWAt d.dmem (off (frontBase m) outputValueOff) ov
  inValue : EWAt d.dmem (off (frontBase m) inputValueOff) inputs.2
  transcriptReg : reg d .rbx = reg m .rdi
  kernelReg : reg d .rbp = (wordEqRegion m).addr
  scratchReg : reg d .r14 = keccakScratch m
  scratchCopy : reg d .r15 = keccakScratch m
  inputReg : reg d .r12 = off (frontBase m) inputValueOff

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {inst values : Array EW}
  {Q : MachineState → Prop}

theorem block_prefix {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {n : Nat} {T : SState} (hwf : (frontEnv m d rs ret).WF)
    (hm : Match (frontEnv m d rs ret) T d') (hmem : writesBelow T n) (hn : n ≤ frameSize + 8) :
    SetupSame m d d' n := by
  have hw := frontBlockSame hwf hm (lo := 0) (hi := n) (Nat.zero_le _) hn
    (fun w h ↦ ⟨(hmem w h).1, Nat.zero_le _, (hmem w h).2⟩)
  simpa only [off_zero, Nat.sub_zero] using hw

omit [Host] in
theorem kernel_same {d d' : DataMem} {w : Array EW}
    (h : EWsAt d (wordEqRegion m).addr w.toList) (hlen : w.size = wordCount)
    (hs : Same d d' (keccakScratch m) NativeRustcVm.KeccakGkr.scratchBytes) :
    EWsAt d' (wordEqRegion m).addr w.toList :=
  NativeRustcVm.Tables.EWsAt.of_same h (hs.sub (o := wordWeightsOff) (k := 24 * wordCount) (by native_decide))
    (by rw [Array.length_toList, hlen])

private theorem keep_dot {d c d' : MachineData} {tr : TState} {w : Array EW} {i : Nat}
    (g : CallGeometry (s := s) m c a inst values dotStack callOff)
    (h : WordKernel m a tr w d) (hs : SetupSame m d c 40) (hk : Kept d.dmem c.dmem)
    (hv : Writes c d' dotStack [fLocal m i 24]) (hsv : Saved c d')
    (hi : bodyOff ≤ i) (hi' : i + 24 ≤ frameSize + 8)
    (hsub : i ≥ 56) :
    TStateAt d'.dmem (reg m .rdi) a tr ∧ FrontSpill m d' ∧ EWsAt d'.dmem (wordEqRegion m).addr w.toList := by
  have ht := setup_transcript g.outer h.transcript hk (by decide : 40 ≤ frameSize + 8) hs
  refine ⟨call_local_tape g hi hi' (by native_decide) ht hsv hv, ?_, ?_⟩
  · refine spillSame h.spill fun j hj ↦ ?_
    have hJ : bodyOff ≤ j ∧ j + 8 ≤ frameSize + 8 ∧ j + 8 ≤ i := by
      change 56 ≤ i at hsub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> (norm_num [logOff, instOff, bodyOff, frameSize]; omega)
    exact (setup_local g.outer.1 hs hJ.1 hJ.2.1).trans
      (local_call_same g hv hJ.1 hi hJ.2.1 hi' (by native_decide) (by native_decide) (.inl hJ.2.2))
  · exact kernel_same h.kernel h.len ((setup_outer g.outer (by native_decide) hs (List.mem_append_left _ scratch_mem)).trans
      (ext_local_same g hv hi hi' (by native_decide) (.inl scratch_mem)))

private theorem dot_output (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (cont : ∀ d', WordKernel m a tr w d' → EWAt d'.dmem (off (frontBase m) outputValueOff) (outDot w values) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b5Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.1
  refine frontBlock hp hpre.1 h.frame b4_in_code (by native_decide) front_b4 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b4_next]) (after_eq front_b4 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b4] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b4] at hm
  have g : CallGeometry (s := s) m st.data a inst values dotStack callOff := geom hpre hb (by native_decide) (by native_decide)
  have hdi : reg st.data .rdi = off (frontBase m) outputValueOff :=
    (hm.regs .rdi (.ptr 0 104) (by native_decide)).trans (eval_ptr0 outputValueOff)
  have hsi : reg st.data .rsi = off (wordEqRegion m).addr (24 * 0) := by
    simpa only [Nat.mul_zero, off_zero] using (hm.regs .rsi (.reg .rbp) (by native_decide)).trans h.kernelReg
  have hdx : (reg st.data .rdx).toNat = keccakOutputWords := by
    rw [matchedReg hm (r := .rdx) (v := .lit keccakOutputWords) (by native_decide)]; rfl
  have hcx : reg st.data .rcx = off (reg m .r8) (24 * keccakOut) := by
    rw [matchedReg hm (r := .rcx) (v := .bin .add .W64 (.reg .r13) (.lit (24 * keccakOut))) (by native_decide)]
    show reg d .r13 + BitVec.ofNat 64 (24 * keccakOut) = _
    rw [h.valuesReg]
  have h8 : (reg st.data .r8).toNat = keccakOutputWords := by
    rw [matchedReg hm (r := .r8) (v := .lit keccakOutputWords) (by native_decide)]; rfl
  have hs := block_prefix hwf hm hmem (by native_decide)
  have hK := kernel_same h.kernel h.len (setup_outer hpre (by native_decide) hs (List.mem_append_left _ scratch_mem))
  rw [b4_next] at hpc
  refine dot_batch g hdot hpc hK h.len (by native_decide)
    ((show keccakOut + keccakOutputWords ≤ keccakInw + keccakInputWords by native_decide).trans (valuesLen hpre).2)
    (by native_decide) (by native_decide) (by native_decide) hdi hsi hdx hcx h8 fun fin hpc' hf hv hW hsv ↦ ?_
  obtain ⟨ht, hSp, hw⟩ := keep_dot g h hs (hm.kept hwf) hW hsv (by native_decide) (by native_decide) (by native_decide)
  have keep (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r13, .r12, .rbp, .r15]) :
      reg fin.data r = reg d r := (hsv.1 r cr).trans (keeps_reg hm (by native_decide) hr)
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ ⟨hf, ht, hSp, hw, h.len,
    (keep .rbx rfl (by simp)).trans h.transcriptReg, (keep .r13 rfl (by simp)).trans h.valuesReg,
    (keep .r12 rfl (by simp)).trans h.valuesLen, (keep .rbp rfl (by simp)).trans h.kernelReg,
    (keep .r15 rfl (by simp)).trans h.scratchReg⟩ hv

omit [Host] in
private theorem input_window_addr (x : BitVec 64) :
    x + 166752#64 = off (off x wordWeightsOff) (24 * keccakOutputWords) := by
  rw [NativeRustcVm.Transcript.off_off, show wordWeightsOff + 24 * keccakOutputWords = 166752 by native_decide]

private theorem dot_input_result {d c d' : MachineData} {w : Array EW} {tr : TState}
    (g : CallGeometry (s := s) m c a inst values dotStack callOff)
    (h : WordKernel m a tr w d) (hO : EWAt d.dmem (off (frontBase m) outputValueOff) (outDot w values))
    (hs : SetupSame m d c 40) (hk : Kept d.dmem c.dmem) (hf : FrontBody m bodyOff d')
    (hv : EWAt d'.dmem (off (frontBase m) inputValueOff) (inDot w values))
    (hW : Writes c d' dotStack [fLocal m inputValueOff 24]) (hsv : Saved c d')
    (hbx : reg d' .rbx = reg m .rdi) (hbp : reg d' .rbp = (wordEqRegion m).addr)
    (h14 : reg d' .r14 = keccakScratch m) (h15 : reg d' .r15 = keccakScratch m)
    (h12 : reg d' .r12 = off (frontBase m) inputValueOff) :
    Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' := by
  obtain ⟨ht, hSp, hw⟩ := keep_dot g h hs hk hW hsv (by native_decide) (by native_decide) (by native_decide)
  have hO' := NativeRustcVm.Layout.EWAt.of_same hO
    ((setup_local g.outer.1 hs (o := outputValueOff) (k := 24) (by native_decide) (by native_decide)).trans
      (local_call_same g hW (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide))) le_rfl
  have hOut : EWsAt d'.dmem (wordEqRegion m).addr (outBatch w).toList := by
    have hh := sliceData hw (j := 0) (n := keccakOutputWords) (by rw [h.len]; native_decide)
    simpa only [Nat.mul_zero, off_zero] using hh
  have hIn : EWsAt d'.dmem (off (keccakScratch m) inputWeightsOff) (inBatch w).toList := by
    have hh := sliceData hw (j := keccakOutputWords) (n := keccakInputWords) (by rw [h.len])
    change EWsAt d'.dmem (off (off (keccakScratch m) wordWeightsOff) _) _ at hh
    rwa [NativeRustcVm.Transcript.off_off] at hh
  exact ⟨hf, ht, hSp, hOut, batchSlice_size .., hIn, batchSlice_size .., hO', hv, hbx, hbp, h14, h15, h12⟩

omit [Host] in
private theorem input_dot_registers :
    let S := after b6 bodyS
    S.reg .rdi = some (.ptr 0 152) ∧
    S.reg .rsi = some (.bin .add .W64 (.reg .r15) (.lit 166752)) ∧
    S.reg .rdx = some (.lit keccakInputWords) ∧
    S.reg .rcx = some (.bin .add .W64 (.lit (24 * keccakInw)) (.reg .r13)) ∧
    S.reg .r8 = some (.lit keccakInputWords) := by
  native_decide

private theorem dot_input_arguments {d c : MachineData} {w : Array EW} {tr : TState} {ret : BitVec 64}
    {S : SState} (h : WordKernel m a tr w d) (hm : Match (frontEnv m d [] ret) S c)
    (hdi : S.reg .rdi = some (.ptr 0 152))
    (hsi : S.reg .rsi = some (.bin .add .W64 (.reg .r15) (.lit 166752)))
    (hdx : S.reg .rdx = some (.lit keccakInputWords))
    (hcx : S.reg .rcx = some (.bin .add .W64 (.lit (24 * keccakInw)) (.reg .r13)))
    (h8 : S.reg .r8 = some (.lit keccakInputWords)) :
    reg c .rdi = off (frontBase m) inputValueOff ∧
    reg c .rsi = off (wordEqRegion m).addr (24 * keccakOutputWords) ∧
    (reg c .rdx).toNat = keccakInputWords ∧
    reg c .rcx = off (reg m .r8) (24 * keccakInw) ∧ (reg c .r8).toNat = keccakInputWords := by
  refine ⟨(hm.regs .rdi _ hdi).trans (eval_ptr0 inputValueOff), ?_, ?_, ?_, ?_⟩
  · rw [matchedReg hm hsi, NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_reg,
      NativeRustcVmX64.Arrays.eval_lit, Env.ofMachine_regs]
    change reg d .r15 + 166752#64 = _
    rw [h.scratchReg]
    exact input_window_addr _
  · exact congrArg BitVec.toNat (matchedReg hm hdx)
  · rw [matchedReg hm hcx, NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_reg,
      NativeRustcVmX64.Arrays.eval_lit, Env.ofMachine_regs]
    change BitVec.ofNat 64 (24 * keccakInw) + reg d .r13 = _
    rw [h.valuesReg, BitVec.add_comm]
  · exact congrArg BitVec.toNat (matchedReg hm h8)

private theorem dot_input (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (hO : EWAt d.dmem (off (frontBase m) outputValueOff) (outDot w values))
    (cont : ∀ d', Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b7Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.1
  refine frontBlock hp hpre.1 h.frame b6_in_code (by native_decide) front_b6 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b6_next]) (after_eq front_b6 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b6] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b6] at hm
  have g : CallGeometry (s := s) m st.data a inst values dotStack callOff := geom hpre hb (by native_decide) (by native_decide)
  obtain ⟨xdi, xsi, xdx, xcx, x8⟩ := input_dot_registers
  obtain ⟨hdi, hsi, hdx, hcx, h8⟩ := dot_input_arguments h hm xdi xsi xdx xcx x8
  have hs := block_prefix hwf hm hmem (by native_decide)
  have hK := kernel_same h.kernel h.len (setup_outer hpre (by native_decide) hs (List.mem_append_left _ scratch_mem))
  rw [b6_next] at hpc
  refine dot_batch g hdot hpc hK h.len (by native_decide) (valuesLen hpre).2
    (by native_decide) (by native_decide) (by native_decide) hdi hsi hdx hcx h8 fun fin hpc' hf hv hW hsv ↦ ?_
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ (dot_input_result g h hO hs (hm.kept hwf) hf hv hW hsv
    ((hsv.1 .rbx rfl).trans ((keeps_reg hm (by native_decide : Keeps (after b6 bodyS) [.rbx, .rbp, .r15]) (by simp)).trans h.transcriptReg))
    ((hsv.1 .rbp rfl).trans ((keeps_reg hm (by native_decide : Keeps (after b6 bodyS) [.rbx, .rbp, .r15]) (by simp)).trans h.kernelReg))
    ((hsv.1 .r14 rfl).trans ((hm.regs .r14 (.reg .r15) (by native_decide)).trans h.scratchReg))
    ((hsv.1 .r15 rfl).trans ((keeps_reg hm (by native_decide : Keeps (after b6 bodyS) [.rbx, .rbp, .r15]) (by simp)).trans h.scratchReg))
    ((hsv.1 .r12 rfl).trans ((hm.regs .r12 (.ptr 0 152) (by native_decide)).trans (eval_ptr0 inputValueOff))))

private theorem guard_short {d : MachineData} (h : 106 ≤ (reg d .r12).toNat) :
    (SBool.or (.cmp .ult .W64 (.reg .r12) (.lit 78)) (.cmp .eq .W64 (.reg .r12) (.lit 78))).eval
      (frontEnv m d []) = false := by
  change (decide ((reg d .r12).toNat < 78) || (reg d .r12 == 78#64)) = false
  have he : reg d .r12 ≠ 78#64 := fun he ↦ by rw [he] at h; contradiction
  simp [Nat.not_lt_of_ge (show 78 ≤ (reg d .r12).toNat by omega), he]

private theorem guard_long {d : MachineData} (h : 106 ≤ (reg d .r12).toNat) :
    (SBool.cmp .ult .W64 (.reg .r12) (.lit 106)).eval (frontEnv m d []) = false :=
  decide_eq_false (Nat.not_lt.mpr h)

/-- Run both checked dot calls and leave the exact batches in the frame and scratch. -/
theorem batch_dots (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (cont : ∀ d', Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  have hv := (valuesLen hpre).1
  rw [← h.valuesLen] at hv
  refine length_guard hp hpre h.frame b3_in_code (by native_decide) front_b3 b3_next (guard_short hv)
    (by native_decide) (by native_decide) (by native_decide) fun _ hf hd hr ↦ ?_
  have h1 := h.of_eq hf hd hr
  refine dot_output hp hpre hdot h1 fun _ h' hOut ↦ ?_
  have hv' := (valuesLen hpre).1
  rw [← h'.valuesLen] at hv'
  refine length_guard hp hpre h'.frame b5_in_code (by native_decide) front_b5 b5_next (guard_long hv')
    (by native_decide) (by native_decide) (by native_decide) fun _ he hd' hr' ↦ ?_
  exact dot_input hp hpre hdot (h'.of_eq he hd' hr') (hd' ▸ hOut) cont

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
