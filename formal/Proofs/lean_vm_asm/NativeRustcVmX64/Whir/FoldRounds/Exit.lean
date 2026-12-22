module

public import NativeRustcVmX64.Whir.FoldRounds.Parts

namespace NativeRustcVmX64.Whir.FoldRounds

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.FoldRounds
open NativeRustcVmX64.Transcript (Frame frameEnv EpiOk)
open NativeRustcVm (EWAt WordAt)

@[expose] public section

/-- The return path leaves the plain sumcheck's claim in the WHIR state on
success, and does not change it on failure. -/
def Returned (m d : MachineData) (x : Option EW) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
    Kept d.dmem st.data.dmem ∧
    OkAl st.data x.isSome ∧ (∀ c, x = some c → EWAt st.data.dmem (pA m) c) ∧
    SameOutside d.dmem st.data.dmem (fun q ↦ InRange (fb m) 96 q ∨ InRange (pA m) 24 q)

end

public section

variable [Host] {k : Nat} {m d : MachineData} {a : NativeRustcVm.Region} {s : TState} {w : WhirStateW}

private abbrev envOf (m d : MachineData) := frameEnv m d 96 [(pA m, 24)]

private theorem wf (h : FoldRoundsPre a s w m) (hf : Frame m 96 slots 8 d) : (envOf m d).WF := by
  have hS : StackOk m foldRoundsStack := h.1.1
  have hF : 96 ≤ foldRoundsStack := Nat.le_add_right _ _
  have hp : OutOk m (tA m) a (pA m) stateBytes foldRoundsStack := h.2.2.2.2.2.1.1
  apply Transcript.frame_wf
  · exact ⟨Mapped.keeps (Transcript.frame_mapped hS hF) hf.kept, Transcript.frame_noWrap hS hF⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨fun i hi ↦ hf.kept _ (hp.1 i (by unfold stateBytes; omega)),
      NativeRustcVm.NoWrap.mono hp.2.1 (by decide : 24 ≤ stateBytes)⟩
  · refine List.pairwise_pair.mpr ?_
    have hb := Transcript.apart_frame hp.2.2.2.2.1 hS.1 hF
    exact (NativeRustcVm.Apart.mono hb le_rfl (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _)
      le_rfl le_rfl).symm

private theorem result_match (hf : Frame m 96 slots 8 d) (hb : reg d .rbx = pA m) :
    Match (envOf m d) resultS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hf.rsp_eval, Transcript.known_ptr rfl hb, trivial⟩ trivial trivial trivial

private theorem same_stores {S : SState} {d' : MachineData} (hwf : (envOf m d).WF)
    (hm : Match (envOf m d) S d') (hs : stores S 24 = true) :
    SameOutside d.dmem d'.dmem (fun q ↦ InRange (fb m) 96 q ∨ InRange (pA m) 24 q) := by
  simp only [stores, List.all_eq_true] at hs
  intro q hq
  apply hm.get?_mem0 hwf
  intro hwr
  obtain ⟨z, hz, b, sz, hb, j, hj, hj', rfl⟩ := Transcript.written_off hwf hwr
  have hz' := hs z hz
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz'
  apply hq
  rcases hz' with ⟨hr, hend⟩ | ⟨hr, hend⟩
  · rw [hr] at hb
    cases hb
    exact .inl (inRange_off_self (by omega) (by native_decide))
  · rw [hr] at hb
    cases hb
    exact .inr (inRange_off_self (by omega) (by native_decide))

private theorem success_claim (c : EW) (hc : EWAt d.dmem (off (outA m) 8) c) {d' : MachineData}
    (hm : Match (envOf m d) (after b5 (after b4 resultS)) d') : EWAt d'.dmem (pA m) c := by
  have hcast := NativeRustcVm.ewAt_iff.mp hc
  have hw : ∀ i (hi : i < 3) (z : UInt64),
      WordAt d.dmem (off (fb m) (40 + 8 * i)) z → WordAt d'.dmem (off (pA m) (8 * i)) z := by
    intro i hi z hword
    have H := success_words
    simp only [List.all_eq_true, List.mem_range, wroteWord, beq_iff_eq] at H
    have hload : (envOf m d).load 0 (40 + 8 * i) 8 = z.toBitVec :=
      Transcript.load_ofMachine rfl hword
    have hv := Transcript.wordAt_write hm (r := 1) rfl (by omega) (H i hi)
    simpa only [Sym.eval, hload, UInt64.ofBitVec_toBitVec] using hv
  rw [NativeRustcVm.ewAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hh := hw 0 (by native_decide) _ (by simpa [off_off] using hcast.1)
    simpa [off_zero] using hh
  · exact hw 1 (by native_decide) _ (by simpa [off_off] using hcast.2.1)
  · exact hw 2 (by native_decide) _ (by simpa [off_off] using hcast.2.2)

omit [Host] in
private theorem low_byte_one (x : BitVec 64) : (BinOp.apply .merge .W8 x 1#64).toNat % 256 = 1 := by
  have h : (BitVec.setWidth 8 (x.replaceLow 1#8)) = 1#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, show BitVec.append (x.drop 8) 1#8 = x.drop 8 ++ 1#8 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, show i < 64 by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg BitVec.toNat h

/-- The tag dispatch executes the matching epilogue for the sumcheck result. -/
theorem exit (hp : Placed code k) (h : FoldRoundsPre a s w m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hf : Frame m 96 slots 8 st.data)
    (hrbx : reg st.data .rbx = pA m) (x : Option EW)
    (hx : OptEWAt st.data.dmem (outA m) x) :
    Eventually (step1 Host.exe) (Returned m st.data x) st := by
  have hwf := wf h hf
  have hret := hf.load_ret (rest := [(pA m, 24)]) (ret := 0) (vars := fun _ ↦ 0)
    h.1.1 (Nat.le_add_right 96 sumcheckPlainStack)
  have tag32 (b : UInt64) (hb : b = 0 ∨ b = 1) (hw : WordAt st.data.dmem (outA m) b) :
      (envOf m st.data).load 0 32 4 = BitVec.ofNat 64 b.toNat := Transcript.load4_of_tag hb hw
  refine exec_at (Transcript.infix_of b4_in_code (by native_decide) hp) run_b4 hwf
    (by intro l hh; cases hh) hpc (result_match hf hrbx) fun st4 hm4 pc4 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply] at pc4
  cases x with
  | none =>
    simp only [tag32 0 (.inl rfl) hx] at pc4
    change st4.pc = Labels.label label_6 at pc4
    rw [hp.label label_6_at] at pc4
    refine exec_at (Transcript.infix_of b6_in_code (by native_decide) hp) (exec_after run_b4 run_b6)
      hwf (by intro l hh; cases hh) pc4 hm4 fun st6 hm6 pc6 ↦ .done _ ?_
    have hs : Match (envOf m st.data) (after b6 (after b4 resultS)) st6.data := after_eq run_b6 ▸ hm6
    obtain ⟨hsv, hsp⟩ := hf.epilogue hwf hs failure_epi
    have ha := failure_ok.1
    simp only [returnOk, Bool.and_eq_true, beq_iff_eq] at ha
    refine ⟨pc6.trans hret, hsp, hsv, hs.kept hwf, ?_, by simp, fun q _ ↦ ?_⟩
    · show (st6.data.regs.get64 .rax).toNat % 256 = 0
      rw [hs.regs .rax _ ha.1.1.1]
      rfl
    · exact congrArg (fun mem ↦ mem.get? q) (hs.dmem_eq hwf failure_ok.2)
  | some c =>
    obtain ⟨htag, hew⟩ := hx
    simp only [tag32 1 (.inr rfl) htag] at pc4
    have hz : st4.pc = Host.addrOf (k + b5Offset) := by
      change st4.pc = Host.addrOf (k + b4Offset + b4.length) at pc4
      rwa [Nat.add_assoc, b4_next] at pc4
    refine exec_at (Transcript.infix_of b5_in_code (by native_decide) hp) (exec_after run_b4 run_b5)
      hwf (by intro l hh; cases hh) hz hm4 fun st5 hm5 pc5 ↦ .done _ ?_
    have hs : Match (envOf m st.data) (after b5 (after b4 resultS)) st5.data := after_eq run_b5 ▸ hm5
    obtain ⟨hsv, hsp⟩ := hf.epilogue hwf hs success_epi
    have ha := success_ok.1
    simp only [returnOk, Bool.and_eq_true, beq_iff_eq] at ha
    refine ⟨pc5.trans hret, hsp, hsv, hs.kept hwf, ?_, ?_, same_stores hwf hs success_ok.2⟩
    · show (st5.data.regs.get64 .rax).toNat % 256 = 1
      rw [hs.regs .rax _ ha.1.1.1]
      exact low_byte_one _
    · intro c' hc'
      cases hc'
      exact success_claim c hew hs

end

end NativeRustcVmX64.Whir.FoldRounds
