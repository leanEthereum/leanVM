module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontBatch

/-! The two cubic dot calls leave their values, equality weights and transcript for the first claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt EWAt)
open NativeRustcVm.KeccakGkr (wordEqOff)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt)
open NativeRustcVm.Layout (Same)

set_option maxRecDepth 1024

@[expose] public section

abbrev outBatch (w : Array EW) := batchSlice w 0 keccakOutputWords
abbrev inBatch (w : Array EW) := batchSlice w keccakInputBase keccakInputWords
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
  inputReg : reg d .r15 = off (frontBase m) inputValueOff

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
    (h : EWsAt d (wordEqRegion m).addr w.toList) (hlen : w.size = 128)
    (hs : Same d d' (keccakScratch m) NativeRustcVm.KeccakGkr.scratchBytes) :
    EWsAt d' (wordEqRegion m).addr w.toList :=
  NativeRustcVm.Tables.EWsAt.of_same h (hs.sub (o := wordEqOff) (k := 3072) (by decide +kernel))
    (by rw [Array.length_toList, hlen])

private theorem keep_dot {d c d' : MachineData} {tr : TState} {w : Array EW} {i : Nat}
    (g : CallGeometry (s := s) m c a inst values dotStack callOff)
    (h : WordKernel m a tr w d) (hs : SetupSame m d c 40) (hk : Kept d.dmem c.dmem)
    (hv : Writes c d' dotStack [fLocal m i 24]) (hsv : Saved c d')
    (hi : bodyOff ≤ i) (hi' : i + 24 ≤ frameSize + 8)
    (hsub : i ≥ 56) :
    TStateAt d'.dmem (reg m .rdi) a tr ∧ FrontSpill m d' ∧ EWsAt d'.dmem (wordEqRegion m).addr w.toList := by
  have ht := setup_transcript g.outer h.transcript hk (by decide : 40 ≤ frameSize + 8) hs
  refine ⟨call_local_tape g hi hi' (by decide) ht hsv hv, ?_, ?_⟩
  · refine spillSame h.spill fun j hj ↦ ?_
    have hJ : bodyOff ≤ j ∧ j + 8 ≤ frameSize + 8 ∧ j + 8 ≤ i := by
      change 56 ≤ i at hsub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> (norm_num [logOff, instOff, bodyOff, frameSize]; omega)
    exact (setup_local g.outer.1 hs hJ.1 hJ.2.1).trans
      (local_call_same g hv hJ.1 hi hJ.2.1 hi' (by decide) (by decide) (.inl hJ.2.2))
  · exact kernel_same h.kernel h.len ((setup_outer g.outer (by decide) hs (List.mem_append_left _ scratch_mem)).trans
      (ext_local_same g hv hi hi' (by decide) (.inl scratch_mem)))

private theorem dot_output (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (cont : ∀ d', WordKernel m a tr w d' → EWAt d'.dmem (off (frontBase m) outputValueOff) (outDot w values) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b7Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.2.1
  refine frontBlock hp hpre.1 h.frame b6_in_code (by decide) front_b6 hwf (frontMatchBody h.frame)
    (fun _ _ ↦ by rw [b6_next]) (after_eq front_b6 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b6] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b6] at hm
  have g : CallGeometry (s := s) m st.data a inst values dotStack callOff := geom hpre hb (by decide) (by decide +kernel)
  have hdi : reg st.data .rdi = off (frontBase m) outputValueOff :=
    (hm.regs .rdi (.ptr 0 104) (by decide +kernel)).trans (eval_ptr0 outputValueOff)
  have hsi : reg st.data .rsi = off (wordEqRegion m).addr (24 * 0) := by
    simpa only [Nat.mul_zero, off_zero] using (hm.regs .rsi (.reg .rbp) (by decide +kernel)).trans h.kernelReg
  have hdx : (reg st.data .rdx).toNat = keccakOutputWords := by
    rw [matchedReg hm (r := .rdx) (v := .lit keccakOutputWords) (by decide +kernel)]; rfl
  have hcx : reg st.data .rcx = off (reg m .r8) (24 * keccakOut) := by
    rw [matchedReg hm (r := .rcx) (v := .bin .add .W64 (.reg .r13) (.lit (24 * keccakOut))) (by decide +kernel)]
    show reg d .r13 + BitVec.ofNat 64 (24 * keccakOut) = _
    rw [h.valuesReg]
  have h8 : (reg st.data .r8).toNat = keccakOutputWords := by
    rw [matchedReg hm (r := .r8) (v := .lit keccakOutputWords) (by decide +kernel)]; rfl
  have hs := block_prefix hwf hm hmem (by decide)
  have hK := kernel_same h.kernel h.len (setup_outer hpre (by decide) hs (List.mem_append_left _ scratch_mem))
  rw [b6_next] at hpc
  refine dot_batch g hdot hpc hK h.len (by decide)
    ((show keccakOut + keccakOutputWords ≤ keccakInw + keccakInputWords by decide).trans (valuesLen hpre).2)
    (by decide) (by decide) (by decide) hdi hsi hdx hcx h8 fun fin hpc' hf hv hW hsv ↦ ?_
  obtain ⟨ht, hSp, hw⟩ := keep_dot g h hs (hm.kept hwf) hW hsv (by decide) (by decide) (by decide)
  have keep (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r13, .r14, .rbp]) :
      reg fin.data r = reg d r := (hsv.1 r cr).trans (keeps_reg hm (by decide +kernel) hr)
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ ⟨hf, ht, hSp, hw, h.len,
    (keep .rbx rfl (by simp)).trans h.transcriptReg, (keep .r13 rfl (by simp)).trans h.valuesReg,
    (keep .r14 rfl (by simp)).trans h.valuesLen, (keep .rbp rfl (by simp)).trans h.kernelReg⟩ hv

omit [Host] in
private theorem input_window_addr (x : BitVec 64) :
    x + 167040#64 = off (off x wordEqOff) (24 * keccakInputBase) := by
  rw [NativeRustcVm.Transcript.off_off, show wordEqOff + 24 * keccakInputBase = 167040 by decide +kernel]

private theorem dot_input_result {d c d' : MachineData} {w : Array EW} {tr : TState}
    (g : CallGeometry (s := s) m c a inst values dotStack callOff)
    (h : WordKernel m a tr w d) (hO : EWAt d.dmem (off (frontBase m) outputValueOff) (outDot w values))
    (hs : SetupSame m d c 40) (hk : Kept d.dmem c.dmem) (hf : FrontBody m bodyOff d')
    (hv : EWAt d'.dmem (off (frontBase m) inputValueOff) (inDot w values))
    (hW : Writes c d' dotStack [fLocal m inputValueOff 24]) (hsv : Saved c d')
    (hbx : reg d' .rbx = reg m .rdi) (hbp : reg d' .rbp = (wordEqRegion m).addr)
    (h14 : reg d' .r14 = keccakScratch m) (h15 : reg d' .r15 = off (frontBase m) inputValueOff) :
    Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' := by
  obtain ⟨ht, hSp, hw⟩ := keep_dot g h hs hk hW hsv (by decide) (by decide) (by decide)
  have hO' := NativeRustcVm.Layout.EWAt.of_same hO
    ((setup_local g.outer.1 hs (o := outputValueOff) (k := 24) (by decide) (by decide)).trans
      (local_call_same g hW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) le_rfl
  have hOut : EWsAt d'.dmem (wordEqRegion m).addr (outBatch w).toList := by
    have hh := sliceData hw (j := 0) (n := keccakOutputWords) (by rw [h.len]; decide)
    simpa only [Nat.mul_zero, off_zero] using hh
  have hIn : EWsAt d'.dmem (off (keccakScratch m) inputWeightsOff) (inBatch w).toList := by
    have hh := sliceData hw (j := keccakInputBase) (n := keccakInputWords) (by rw [h.len]; decide)
    change EWsAt d'.dmem (off (off (keccakScratch m) wordEqOff) _) _ at hh
    rwa [NativeRustcVm.Transcript.off_off] at hh
  exact ⟨hf, ht, hSp, hOut, batchSlice_size .., hIn, batchSlice_size .., hO', hv, hbx, hbp, h14, h15⟩

private theorem dot_input_arguments {d c : MachineData} {w : Array EW} {tr : TState} {ret : BitVec 64}
    (h : WordKernel m a tr w d)
    (hm : Match (frontEnv m d (argRest m) ret) (after b8 argsS) c)
    (hArg : (frontEnv m d (argRest m) ret).load 1 0 8 = stackArg m 0) :
    reg c .rdi = off (frontBase m) inputValueOff ∧
    reg c .rsi = off (wordEqRegion m).addr (24 * keccakInputBase) ∧
    (reg c .rdx).toNat = keccakInputWords ∧
    reg c .rcx = off (reg m .r8) (24 * keccakInw) ∧ (reg c .r8).toNat = keccakInputWords := by
  refine ⟨(hm.regs .rdi (.ptr 0 128) (by decide +kernel)).trans (eval_ptr0 inputValueOff), ?_, ?_, ?_, ?_⟩
  · let z : Sym := .bin .add .W64 (.load 1 0 8) (.lit 167040)
    have hh := matchedReg hm (r := .rsi) (v := z) (by decide +kernel)
    have hz : z.eval (frontEnv m d (argRest m) ret) =
        (frontEnv m d (argRest m) ret).load 1 0 8 + 167040#64 := by
      dsimp only [z]
      sym_simp
    exact hh.trans (hz.trans ((congrArg (· + 167040#64) hArg).trans (input_window_addr _)))
  · exact congrArg BitVec.toNat (matchedReg hm (r := .rdx) (v := .lit keccakInputWords) (by decide +kernel))
  · let z : Sym := .bin .add .W64 (.lit (24 * keccakInw)) (.reg .r13)
    have hh := matchedReg hm (r := .rcx) (v := z) (by decide +kernel)
    have hz : z.eval (frontEnv m d (argRest m) ret) = BitVec.ofNat 64 (24 * keccakInw) + reg d .r13 := rfl
    exact hh.trans (hz.trans ((BitVec.add_comm _ _).trans (congrArg (· + BitVec.ofNat 64 (24 * keccakInw)) h.valuesReg)))
  · exact congrArg BitVec.toNat (matchedReg hm (r := .r8) (v := .lit keccakInputWords) (by decide +kernel))

private theorem dot_input (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (hO : EWAt d.dmem (off (frontBase m) outputValueOff) (outDot w values))
    (cont : ∀ d', Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let E := frontEnv m d (argRest m) (Host.addrOf (k + b9Offset)).toBitVec
  have hwf : E.WF := frontWfArgs hpre h.frame
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.2.2.1
  refine frontBlock hp hpre.1 h.frame b8_in_code (by decide) front_b8 hwf (frontMatchArgs h.frame)
    (fun _ _ ↦ by rw [b8_next]) (after_eq front_b8 ▸ hmid) (fun w hw ↦ ?_) fun st hb hm hpc ↦ ?_
  · rw [← after_eq front_b8] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b8] at hm
  have g : CallGeometry (s := s) m st.data a inst values dotStack callOff := geom hpre hb (by decide) (by decide +kernel)
  have hArg : E.load 1 0 8 = stackArg m 0 := frontLoadArg hpre h.frame (i := 0) (by decide)
  obtain ⟨hdi, hsi, hdx, hcx, h8⟩ := dot_input_arguments h hm hArg
  have hs := block_prefix hwf hm hmem (by decide)
  have hK := kernel_same h.kernel h.len (setup_outer hpre (by decide) hs (List.mem_append_left _ scratch_mem))
  rw [b8_next] at hpc
  refine dot_batch g hdot hpc hK h.len (by decide) (valuesLen hpre).2
    (by decide) (by decide) (by decide) hdi hsi hdx hcx h8 fun fin hpc' hf hv hW hsv ↦ ?_
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont _ (dot_input_result g h hO hs (hm.kept hwf) hf hv hW hsv
    ((hsv.1 .rbx rfl).trans ((keeps_reg hm (by decide +kernel : Keeps (after b8 argsS) [.rbx, .rbp]) (by simp)).trans h.transcriptReg))
    ((hsv.1 .rbp rfl).trans ((keeps_reg hm (by decide +kernel : Keeps (after b8 argsS) [.rbx, .rbp]) (by simp)).trans h.kernelReg))
    ((hsv.1 .r14 rfl).trans ((hm.regs .r14 (.load 1 0 8) (by decide +kernel)).trans hArg))
    ((hsv.1 .r15 rfl).trans ((hm.regs .r15 (.ptr 0 128) (by decide +kernel)).trans (eval_ptr0 inputValueOff))))

/-- Run both checked dot calls and leave the exact batches in the frame and scratch. -/
theorem batch_dots (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {w : Array EW} {tr : TState} (h : WordKernel m a tr w d)
    (cont : ∀ d', Batched m a tr (outBatch w) (outDot w values) (inBatch w, inDot w values) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  refine length_guard hp hpre h.frame h.valuesLen b5_in_code (by decide) front_b5 b5_next (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun _ hf hd hr ↦ ?_
  refine dot_output hp hpre hdot (h.of_eq hf hd hr) fun _ h' hOut ↦ ?_
  refine length_guard hp hpre h'.frame h'.valuesLen b7_in_code (by decide) front_b7 b7_next (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fun _ he hd' hr' ↦ ?_
  exact dot_input hp hpre hdot (h'.of_eq he hd' hr') (hd' ▸ hOut) cont

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
