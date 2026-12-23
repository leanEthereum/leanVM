module

public import NativeRustcVmX64.Whir.FoldRounds.Exec
public import NativeRustcVmX64.Spec.Whir
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVmX64.Whir.FoldRounds.Exec

namespace NativeRustcVmX64.Whir.FoldRounds

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.FoldRounds
open NativeRustcVmX64.Transcript (Frame frameEnv)
open NativeRustcVm (EWAt WordAt)

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m 96
abbrev tA (m : MachineData) := reg m .rdi
abbrev pA (m : MachineData) := reg m .rdx
abbrev count (m : MachineData) := (reg m .rsi).toNat
abbrev tailOff (w : WhirStateW) := 32 + 24 * w.alphas.size
abbrev outA (m : MachineData) := off (fb m) 32
abbrev claimA (m : MachineData) := off (fb m) 8
abbrev alphaA (m : MachineData) (w : WhirStateW) := off (pA m) (tailOff w)

/-- The state with the claim copied into the frame, the alpha count extended, and
all six native arguments set for the single, plain sumcheck call. -/
structure HeadAt (m : MachineData) (w : WhirStateW) (d : MachineData) : Prop where
  frame : Frame m 96 slots 0 d
  rdi : reg d .rdi = outA m
  rsi : reg d .rsi = tA m
  rdx : reg d .rdx = claimA m
  rcx : reg d .rcx = 3#64
  r8 : reg d .r8 = alphaA m w
  r9 : reg d .r9 = reg m .rsi
  rbx : reg d .rbx = pA m
  len : WordAt d.dmem (off (pA m) 24) (w.alphas.size + count m).toUInt64
  claim : EWAt d.dmem (claimA m) w.claim
  same : SameOutside m.dmem d.dmem (fun q ↦ InRange (fb m) 96 q ∨ InRange (off (pA m) 24) 8 q)

end

public section

private abbrev envOf (m : MachineData) (ret : BitVec 64) : Env := frameEnv m m 96 [(pA m, 32)] (ret := ret)

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {w : WhirStateW}

private theorem stack_ok (h : FoldRoundsPre a s w m) : StackOk m foldRoundsStack := h.1.1

private theorem state_out (h : FoldRoundsPre a s w m) :
    OutOk m (tA m) a (pA m) stateBytes foldRoundsStack := h.2.2.2.2.2.1.1

private theorem state_rep (h : FoldRoundsPre a s w m) : WhirStateAt m.dmem (pA m) w := h.2.2.1

private theorem alphas_cap (h : FoldRoundsPre a s w m) : w.alphas.size + count m ≤ 30 := h.2.2.2.2.1

private theorem entry_wf (h : FoldRoundsPre a s w m) (ret : BitVec 64) : (envOf m ret).WF := by
  have hS := stack_ok h
  have hp := state_out h
  have hF : 96 ≤ foldRoundsStack := Nat.le_add_right _ _
  apply Transcript.frame_wf
  · exact ⟨Transcript.frame_mapped hS hF, Transcript.frame_noWrap hS hF⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨fun i hi ↦ hp.1 i (by unfold stateBytes; omega),
      NativeRustcVm.NoWrap.mono hp.2.1 (by decide : 32 ≤ stateBytes)⟩
  · refine List.pairwise_pair.mpr ?_
    have hb := Transcript.apart_frame hp.2.2.2.2.1 hS.1 hF
    exact (NativeRustcVm.Apart.mono hb le_rfl (Nat.add_le_add_left (by decide : 32 ≤ stateBytes) _)
      le_rfl le_rfl).symm

private theorem entry_match (ret : BitVec 64) : Match (envOf m ret) entryS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨Frame.entry.rsp_eval, Transcript.known_ptr rfl rfl, trivial⟩ trivial trivial trivial

private theorem load_len (h : FoldRoundsPre a s w m) (ret : BitVec 64) :
    (envOf m ret).load 1 24 8 = BitVec.ofNat 64 w.alphas.size :=
  Transcript.load_ofMachine rfl (state_rep h).alphas.2.1

private theorem new_count (h : FoldRoundsPre a s w m) (ret : BitVec 64) :
    newLength.eval (envOf m ret) = BitVec.ofNat 64 (w.alphas.size + count m) := by
  simp only [newLength, Sym.eval, BinOp.apply, low_W64, ext_W64, load_len h ret,
    BitVec.ofNat_add]
  rw [show (envOf m ret).regs .rsi = reg m .rsi from rfl, BitVec.ofNat_toNat]
  rfl

private theorem slots_address (h : FoldRoundsPre a s w m) (ret : BitVec 64) :
    alphaSlots.eval (envOf m ret) = alphaA m w := by
  simp only [alphaSlots, Sym.eval, BinOp.apply, low_W64, ext_W64, load_len h ret]
  change pA m + 32#64 + ((BitVec.ofNat 64 w.alphas.size + BitVec.ofNat 64 w.alphas.size * 2#64) * 8#64) = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  unfold tailOff
  omega

omit [Host] in
private theorem wrote_eq {S : SState} {r o : Nat} {v : Sym} (hw : wroteWord S r o v = true) :
    ∀ i < 8, findWrite r (o + i) S.mem = some (v, i) := by
  simp only [wroteWord, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
  exact hw

private theorem copied_word (h : FoldRoundsPre a s w m) {ret : BitVec 64} {d : MachineData}
    (hm : Match (envOf m ret) (after b3 s1) d) {i : Nat} (hi : i < 3) :
    WordAt d.dmem (off (fb m) (8 + 8 * i))
      ([w.claim.c0, w.claim.c1, w.claim.c2][i]'(by simpa using hi)) := by
  have hw := head_ok
  simp only [headOk, Bool.and_eq_true] at hw
  have hws := hw.1.1.2
  rw [List.all_eq_true] at hws
  have hf := Transcript.wordAt_write hm (r := 0) rfl (by omega) (wrote_eq (hws i (List.mem_range.mpr hi)))
  have he := (NativeRustcVm.ewAt_iff.mp (state_rep h).claim)
  have hload : ∀ i (hi : i < 3), (envOf m ret).load 1 (8 * i) 8 =
        ([w.claim.c0, w.claim.c1, w.claim.c2][i]'(by simpa using hi)).toBitVec := by
    intro j hj
    interval_cases j
    · exact Transcript.load_ofMachine rfl (by simpa using he.1)
    · exact Transcript.load_ofMachine rfl he.2.1
    · exact Transcript.load_ofMachine rfl he.2.2
  simpa only [Sym.eval, hload i hi, UInt64.ofBitVec_toBitVec] using hf

private theorem head_at (h : FoldRoundsPre a s w m) {ret : BitVec 64} {d : MachineData}
    (hm : Match (envOf m ret) (after b3 s1) d) : HeadAt m w d := by
  have hwf := entry_wf h ret
  have hk := head_ok
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hs⟩, hx⟩, hc⟩, h9⟩, _⟩, hb⟩, _⟩, _⟩, hl⟩, hstores⟩ := hk
  refine ⟨Frame.of_prologue Frame.entry hwf hm head_prologue (by native_decide) (by native_decide),
    hm.regs .rdi _ hd, hm.regs .rsi _ hs, hm.regs .rdx _ hx, hm.regs .rcx _ hc,
    (hm.regs .r8 _ head_alpha_slots).trans (slots_address h ret), hm.regs .r9 _ h9,
    (hm.regs .rbx _ hb).trans (Transcript.eval_ptr rfl), ?_, ?_, ?_⟩
  · have hn := Transcript.wordAt_write hm (r := 1) rfl (by native_decide) (wrote_eq hl)
    simpa only [new_count h ret, show ∀ n : Nat, UInt64.ofBitVec (BitVec.ofNat 64 n) = n.toUInt64
      from fun _ ↦ rfl] using hn
  · rw [NativeRustcVm.ewAt_iff]
    exact ⟨copied_word h hm (i := 0) (by native_decide),
      by simpa [off_off] using copied_word h hm (i := 1) (by native_decide),
      by simpa [off_off] using copied_word h hm (i := 2) (by native_decide)⟩
  · intro q hq
    apply hm.get?_mem0 hwf
    intro hwr
    obtain ⟨z, hz, b, sz, hb, j, hj, hj', rfl⟩ := Transcript.written_off hwf hwr
    rw [List.all_eq_true] at hstores
    have hz' := hstores z hz
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz'
    apply hq
    rcases hz' with ⟨hr, hend⟩ | ⟨hr, hlo, hend⟩
    · rw [hr] at hb
      cases hb
      exact .inl (inRange_off_self (by omega) (by native_decide))
    · rw [hr] at hb
      cases hb
      refine .inr ?_
      rw [show j = 24 + (j - 24) by omega, ← off_off]
      exact inRange_off_self (by omega) (by native_decide)

/-- The bounded resize does not reject: the machine reaches the call to the actual
plain sumcheck with the current claim and the appended alpha slice. -/
theorem enter (hp : Placed code k) (h : FoldRoundsPre a s w m) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel ∧
      retOf st.data = Host.addrOf (k + b4Offset) ∧ HeadAt m w st.data)
      ⟨m, Labels.label entryLabel⟩ := by
  let r := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf := entry_wf h r
  rw [hp.label entry_at]
  refine exec_then (Transcript.infix_of b0_in_code (by native_decide) hp) run_b0 hwf
    (by intro l hh; cases hh) (entry_match r) fun st0 hm0 pc0 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at pc0
  have hn := alphas_cap h
  have hv : (envOf m r).load 1 24 8 + (envOf m r).regs .rsi =
      BitVec.ofNat 64 (w.alphas.size + count m) := new_count h r
  have hNat : (BitVec.ofNat 64 (w.alphas.size + count m)).toNat = w.alphas.size + count m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hgt : ¬ (BitVec.ofNat 64 (w.alphas.size + count m)).toNat > 30 := by omega
  have hb (x : BitVec 64) : (!x.ult 30#64 && !(x == 30#64)) = decide (30 < x.toNat) := by
    change (!decide (x.toNat < 30) && !(x == 30#64)) = _
    by_cases hlt : x.toNat < 30
    · simp [hlt, show ¬30 < x.toNat by omega]
    · by_cases he : x = 30#64
      · simp [he]
      · have : x.toNat ≠ 30 := fun h ↦ he (BitVec.eq_of_toNat_eq h)
        simp [hlt, beq_eq_false_iff_ne.mpr he, show 30 < x.toNat by omega]
  rw [hv, hb, decide_eq_false hgt] at pc0
  simp only [Bool.false_eq_true, ↓reduceIte] at pc0
  refine exec_at (Transcript.infix_of b1_in_code (by native_decide) hp) (exec_after run_b0 run_b1)
    hwf (by intro l hh; cases hh) pc0 hm0 fun st1 hm1 pc1 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.ult_eq_decide] at pc1
  rw [hv, hNat, load_len h r, BitVec.toNat_ofNat] at pc1
  have hlen : w.alphas.size % 2 ^ 64 = w.alphas.size := Nat.mod_eq_of_lt (by omega)
  simp only [hlen, show ¬ w.alphas.size + count m < w.alphas.size by omega,
    decide_false, Bool.not_false, ↓reduceIte, hp.label label_4_at] at pc1
  refine exec_at (Transcript.infix_of b3_in_code (by native_decide) hp) (exec_after run_b1 run_b3)
    hwf (fun _ _ ↦ rfl) pc1 hm1 fun st3 hm3 pc3 ↦ .done _ ?_
  exact ⟨pc3.1, pc3.2.trans (by rw [Nat.add_assoc, b3_next]),
    head_at h (after_eq run_b3 ▸ hm3)⟩

end

end NativeRustcVmX64.Whir.FoldRounds
