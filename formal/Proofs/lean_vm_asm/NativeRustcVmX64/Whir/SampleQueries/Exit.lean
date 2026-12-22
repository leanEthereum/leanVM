module

public import NativeRustcVmX64.Whir.SampleQueries.Basic

/-! Both verdict paths share the sampler's register-restoring epilogue. -/

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv MidOk)
open NativeRustcVm (BufWordsAt)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData}

omit [Host] in
theorem mergeAlOne (x : BitVec 64) : (BinOp.apply .merge .W8 x 1#64).toNat % 256 = 1 := by
  have h : (BitVec.setWidth 8 (x.replaceLow 1#8)) = 1#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, show BitVec.append (x.drop 8) 1#8 = x.drop 8 ++ 1#8 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, show i < 64 by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg BitVec.toNat h

private theorem epilogue (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! label_13) (hb : Body m st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = retOf m ∧ rspOf d.data = rspOf m + 8#64 ∧
      Saved m d.data ∧ d.data.dmem = st.data.dmem ∧ reg d.data .rax = reg st.data .rax) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hb.fr.kept
  refine exec_at (Transcript.infix_of b18_in_code (by decide) hp) run_b18 hwf
    (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label label_13_at)) hb.mid fun d hm hret ↦ .done _ ?_
  obtain ⟨he, hmem, hax⟩ := epi_ok
  have hm' : Match (frameEnv m st.data 144 []) (after b18 midS) d.data := after_eq run_b18 ▸ hm
  obtain ⟨hsv, hsp⟩ := hb.fr.epilogue hwf hm' he
  exact ⟨hret.trans (hb.fr.load_ret (stack h) hF), hsp, hsv, hm'.dmem_eq hwf hmem, hm'.regs _ _ hax⟩

/-- The already-set success byte is preserved by `b18`, and the saved registers and return address
are restored without changing the model's buffer or transcript. -/
theorem returnSuccess (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! label_13) (hb : Body m st.data)
    (hal : (reg st.data .rax).toNat % 256 = 1) {qs : List UInt64} {s : TState}
    (hbuf : BufWordsAt st.data.dmem (output m) queryCap qs)
    (hts : TStateAt st.data.dmem (transcript m) a s)
    (hmodel : auxP (depth m) (count m) (count m) s0 = (qs.toArray, s)) :
    Eventually (step1 Host.exe) (Post a s0 m) st := by
  apply Eventually.mono (epilogue hp h hpc hb)
  rintro d ⟨hret, hsp, hsv, hmem, hax⟩
  refine ⟨hret, hsp, ?_, ⟨qs.toArray, s, ?_, ?_, ?_⟩, ?_, hsv⟩
  · change (reg d.data .rax).toNat % 256 = 1
    rwa [hax]
  · rw [sampleQueries_run, hmodel]
  · simpa only [hmem, List.toList_toArray] using hbuf
  · rwa [hmem]
  · intro p hp'
    rw [hmem]
    apply hb.same p
    rintro ((ho | ht) | hf)
    · exact hp' (.inl ⟨_, List.mem_cons_self .., ho⟩)
    · exact hp' (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ht⟩)
    · exact hp' (.inr hf)

/-- Normal completion enters `b16` to set AL before the shared epilogue. -/
theorem finish (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! label_14) (hb : Body m st.data)
    {qs : List UInt64} {s : TState} (hbuf : BufWordsAt st.data.dmem (output m) queryCap qs)
    (hts : TStateAt st.data.dmem (transcript m) a s)
    (hmodel : auxP (depth m) (count m) (count m) s0 = (qs.toArray, s)) :
    Eventually (step1 Host.exe) (Post a s0 m) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hb.fr.kept
  refine exec_at (Transcript.infix_of b16_in_code (by decide) hp) run_b16 hwf
    (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label label_14_at)) hb.mid fun d hm hnext ↦ ?_
  have hm' : Match (frameEnv m st.data 144 []) (after b16 midS) d.data := after_eq run_b16 ▸ hm
  have hmem : (after b16 midS).mem = [] := by decide +kernel
  have hd := hm'.dmem_eq hwf hmem
  have hb' := hb.block (context h) hwf hm' (by decide +kernel) slots_le (fun q hw ↦ by
    obtain ⟨w, hw, _⟩ := hw; rw [hmem] at hw; cases hw)
  have hax : (after b16 midS).reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by decide +kernel
  have ha : reg d.data .rax = BinOp.apply .merge .W8 (reg st.data .rax) 1#64 := hm'.regs _ _ hax
  exact returnSuccess hp h hnext hb' (ha ▸ mergeAlOne _) (hd ▸ hbuf)
    (hd ▸ hts) hmodel

/-- At the capacity guard's failure label the machine returns zero with no further writes.
The loop proof rules out this branch under `SampleQueriesPre`. -/
theorem returnFull (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! label_12) (hb : Body m st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = retOf m ∧ rspOf d.data = rspOf m + 8#64 ∧
      Saved m d.data ∧ d.data.dmem = st.data.dmem ∧ reg d.data .rax = 0#64) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hb.fr.kept
  refine exec_at (Transcript.infix_of b17_in_code (by decide) hp) run_b17 hwf
    (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label label_12_at)) hb.mid fun d hm hnext ↦ ?_
  have hm' : Match (frameEnv m st.data 144 []) (after b17 midS) d.data := after_eq run_b17 ▸ hm
  have hmem : (after b17 midS).mem = [] := by decide +kernel
  have hd := hm'.dmem_eq hwf hmem
  have hb' := hb.block (context h) hwf hm' (by decide +kernel) slots_le (fun q hw ↦ by
    obtain ⟨w, hw, _⟩ := hw; rw [hmem] at hw; cases hw)
  have hax : (after b17 midS).reg .rax = some (.lit 0) := by decide +kernel
  have htarget : d.pc = Kraken.Labels.label! label_13 := by
    simp only [PcOk] at hnext
    rw [hnext, Nat.add_assoc, b17_next]
    exact (hp.label label_13_at).symm
  exact Eventually.mono (epilogue hp h htarget hb') fun _ ⟨hr, hs, hv, hm, ha⟩ ↦
    ⟨hr, hs, hv, hm.trans hd, ha.trans (hm'.regs _ _ hax)⟩

end

end NativeRustcVmX64.Whir.SampleQueries
