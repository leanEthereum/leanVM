module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Keep

/-! Save the arguments and clear the 1600 bit weights in groups of five. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero toNat_off Mapped.keeps)
open LeanVM.Protocol.Verifier NativeVm.Math.Keccak

@[expose] public section

/-- The state before zeroing group `j`. -/
structure ZeroInv (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : ArgLocals m0 st.dmem
  weights : ElemsAt st.dmem (wA m0) (fun _ ↦ 0) (10 * j)
  rdi : reg st .rdi = wA m0
  rax : reg st .rax = BitVec.ofNat 64 (240 * j)
  j_lt : j < 160

/-- Before processing word `j`, the weights contain the first `j` words' contributions. -/
def weightPrefix (words : Array EW) (j : Nat) : Array EW :=
  wordsPrefix (Array.replicate keccakBits 0) j outputWordWindows
    (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ words.getD w 0)

structure WordInv (m0 : MachineData) (words : Array EW) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : ArgLocals m0 st.dmem
  w : ElemsAt st.dmem (wA m0) ((weightPrefix words j).getD · 0) 1600
  rdi : reg st .rdi = wA m0
  rax : reg st .rax = BitVec.ofNat 64 j

end

public section

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

private theorem prologue (hp : Placed code k) (h : PreOk inst segment outputWeights m0) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 0 s'.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let env := frameEnv m0 m0 1328 [(argA m0, 16)] (fun _ ↦ 0) 0
  have hwf : env.WF := wf_body h (fun _ h ↦ h)
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
      ⟨arg_alias 0, arg_alias 1, trivial⟩
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm
    fun st hm' hpc ↦ ?_
  obtain ⟨hpro, hws, hspill, hrdi, hrax⟩ := ok_b0
  have hf : Frame m0 1328 slots 8 st.data :=
    Frame.of_prologue Frame.entry hwf hm' hpro slots_le' (by native_decide)
  have hs := sameOutside_low hwf hm' (r := 0) rfl (by native_decide) hws
  have hb : Body m0 st.data :=
    ⟨hf, NativeRustcVm.Transcript.SameOutside.mono hs fun _ hq ↦ frame_out h hq⟩
  have spill : ∀ p ∈ spills, NativeRustcVm.WordAt st.data.dmem (off (fbA m0) p.1)
      (UInt64.ofBitVec (reg m0 p.2)) := fun p hp' ↦
    wordAt_write hm' (r := 0) (o := p.1) (v := .reg p.2) rfl
      (spills_fit p hp') (hspill p hp')
  refine .done _ ⟨?_, hb, ⟨spill (16,.rdi) (by simp [spills]), spill (56,.rcx) (by simp [spills]),
    spill (64,.rsi) (by simp [spills]), spill (96,.r9) (by simp [spills]),
    spill (72,.rdx) (by simp [spills]), spill (104,.r8) (by simp [spills])⟩,
    (fun _ hi ↦ by omega), ?_, hm'.regs .rax _ hrax, by decide⟩
  · simp only [PcOk] at hpc
    exact hpc.trans (by rw [Nat.add_assoc, b0_next])
  · exact (hm'.regs .rdi _ hrdi).trans (load_arg h (fun _ _ ↦ rfl) (i := 1) (by native_decide))

private theorem zero_step (hp : Placed code k) (h : PreOk inst segment outputWeights m0)
    {j : Nat} {st : MachineState} (hc : st.pc = Host.addrOf (k + b1Offset))
    (hi : ZeroInv m0 j st.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ j + 1 = 160 ∧ Body m0 s'.data ∧
        ArgLocals m0 s'.data.dmem ∧ ElemsAt s'.data.dmem (wA m0) (fun _ ↦ 0) 1600 ∧
        reg s'.data .rdi = wA m0)) st := by
  let a := off (wA m0) (240 * j)
  let env := frameEnv m0 st.data 1328 [(argA m0, 16), (a, 240)] (fun _ ↦ 0) 0
  have hn := nums h
  have hj := hi.j_lt
  have hw := hn.w
  have hr := hn.r2
  have ha : a.toNat = (wA m0).toNat + 240 * j := toNat_off (by omega)
  have hab := argA_toNat h
  have hfb := fbA_toNat h
  have := hn.r1
  have hmapped : NativeRustcVm.Mapped m0.dmem (wA m0) 38400 :=
    (Areas.ok h.areas (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
  have hwf : env.WF := by
    refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; native_decide)) hi.body.frame.kept,
      frame_noWrap h.st (by rw [stack_eq]; native_decide)⟩ (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨Mapped.keeps h.args.1 hi.body.frame.kept, by show (argA m0).toNat + 16 ≤ _; omega⟩
      · exact ⟨Mapped.keeps (mapped_off hmapped (by omega)) hi.body.frame.kept,
          by show a.toNat + 240 ≤ _; omega⟩
    · have hframeArgs : NativeRustcVm.Apart (fbA m0) 1336 (argA m0) 16 := Or.inl (by omega)
      have hframeA : NativeRustcVm.Apart (fbA m0) 1336 a 240 := by
        unfold NativeRustcVm.Apart
        rcases hn.ws with h' | h' <;> omega
      have hargsA : NativeRustcVm.Apart (argA m0) 16 a 240 := by
        unfold NativeRustcVm.Apart
        rcases hn.wa with h' | h' <;> omega
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr hargsA⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hframeArgs
      · exact hframeA
  have hm : Match env zeroS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hi.body.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    change reg st.data .rdi + reg st.data .rax = a + 0#64
    rw [hi.rdi, hi.rax, BitVec.add_zero]
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf nofun hc hm fun st' hm' hc' ↦ ?_
  obtain ⟨hmid, hwi, hz, hax, hdx⟩ := ok_b1
  have hf := Frame.of_block hi.body.frame hwf hm' hmid slots_le'
  have hs : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange a 240) :=
    sameOutside_region hwf hm' (r := 2) rfl (fun w hw' ↦ by
      obtain ⟨hr, hl, hh⟩ := withinR_spec hwi w hw'; exact ⟨hr, hl, hh⟩)
  have hin : ∀ q, NativeRustcVm.InRange a 240 q → NativeRustcVm.InRange (wA m0) 38400 q :=
    fun _ hq ↦ off_in (by unfold NativeRustcVm.NoWrap; omega) (by omega) hq
  have hb : Body m0 st'.data :=
    ⟨hf, fun q hq ↦ (hs q fun hq' ↦ hq (Or.inr (Or.inl (hin q hq')))).trans (hi.body.same q hq)⟩
  have kp {o : Nat} {w : UInt64} (ho : o + 8 ≤ 1336)
      (hword : NativeRustcVm.WordAt st.data.dmem (off (fbA m0) o) w) :
      NativeRustcVm.WordAt st'.data.dmem (off (fbA m0) o) w :=
    keep_off_w h (o := 240 * j) (n := 240) (by omega) hs
      (by rw [NativeRustcVm.length_wordBytes, fb_off h (by omega)]; omega) hword
  have hargs : ArgLocals m0 st'.data.dmem := ⟨kp (by native_decide) hi.args.out, kp (by native_decide) hi.args.seg,
    kp (by native_decide) hi.args.ip, kp (by native_decide) hi.args.ov, kp (by native_decide) hi.args.il,
    kp (by native_decide) hi.args.wp⟩
  have hz' {q : Nat} (hq : q < 30) : ∀ i < 8,
      findWrite 2 (8 * q + i) (after b1 zeroS).mem = some (.lit 0, i) := by
    intro i h'i
    simpa only [Nat.zero_add] using beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hz q (List.mem_range.mpr hq)) i (List.mem_range.mpr h'i))
  have hznew : ∀ u < 10, NativeRustcVm.EWAt st'.data.dmem (off (wA m0) (24 * (10 * j + u))) 0 := by
    intro u hu
    have e : off a (24 * u) = off (wA m0) (24 * (10 * j + u)) := by
      dsimp only [a]; rw [NativeRustcVm.Transcript.off_off]; congr 1; omega
    rw [← e]
    exact Match.ewAt_write hm' (r := 2) (o := 24 * u) (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0) rfl
      (by omega) (by simpa only [show 8 * (3 * u) = 24 * u by omega] using hz' (q := 3 * u) (by omega))
      (by simpa only [show 8 * (3 * u + 1) = 24 * u + 8 by omega] using hz' (q := 3 * u + 1) (by omega))
      (by simpa only [show 8 * (3 * u + 2) = 24 * u + 16 by omega] using hz' (q := 3 * u + 2) (by omega))
  have hw' : ElemsAt st'.data.dmem (wA m0) (fun _ ↦ 0) (10 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hbound : (wA m0).toNat + 24 * (10 * j + 10) ≤ 2 ^ 64 := by
      apply Nat.le_trans _ hw
      exact Nat.add_le_add_left (show 24 * (10 * j + 10) ≤ 38400 by omega) _
    have hsame : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
        (NativeRustcVm.InRange (off (wA m0) (24 * (10 * j))) (24 * 10)) := by
      rw [show 24 * (10 * j) = 240 * j by omega]
      exact hs
    exact ElemsAt.grow hi.weights hbound hsame hznew
  have hd : reg st'.data .rdi = wA m0 := (atoms_eq hm' hdx (by simp)).trans hi.rdi
  have ev : nextZero.eval env = BitVec.ofNat 64 (240 * (j + 1)) := by
    unfold nextZero
    change (240#64 + reg st.data .rax) = _
    rw [hi.rax]
    rw [add_ofNat', show 240 + 240 * j = 240 * (j + 1) by omega]
  have hlit : (Sym.lit 38400).eval env = BitVec.ofNat 64 38400 := rfl
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, ev, hlit,
    beq_ofNat (by omega : 240 * (j+1) < 2^64) (by decide : 38400 < 2^64)] at hc'
  by_cases hend : j + 1 = 160
  · rw [decide_eq_true (show 240 * (j + 1) = 38400 by omega)] at hc'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc'
    exact .done _ (Or.inr ⟨hc'.trans (by rw [Nat.add_assoc, b1_next]), hend, hb, hargs,
      by simpa only [hend] using hw', hd⟩)
  · rw [decide_eq_false (show ¬ 240 * (j + 1) = 38400 by omega)] at hc'
    simp only [Bool.not_false, ite_true] at hc'
    exact .done _ (Or.inl ⟨hc'.trans (label_of_infix hp b1_in_code rfl),
      hb, hargs, hw', hd, (hm'.regs .rax _ hax).trans ev, by omega⟩)

/-- From entry to the first word with its destination array fully zeroed. -/
theorem initialize_weights (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b5Offset) ∧
      WordInv m0 outputWeights 0 s'.data) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let h := preOk hpre
  refine (prologue hp h).bind fun st ⟨hc, hi⟩ ↦ ?_
  have hzero : Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + b2Offset) ∧ Body m0 s'.data ∧ ArgLocals m0 s'.data.dmem ∧
      ElemsAt s'.data.dmem (wA m0) (fun _ ↦ 0) 1600 ∧ reg s'.data .rdi = wA m0) st :=
    loop (fun n (s : MachineState) ↦ ∃ j, n = 160 - j ∧
        s.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 j s.data)
      (fun _ s ⟨j, hn, hs, hj⟩ ↦ (zero_step hp h hs hj).mono fun s' hs ↦ by
        rcases hs with ⟨hc, hi'⟩ | ⟨hc, -, hb, ha, hw, hd⟩
        · have := hj.j_lt
          exact Or.inr ⟨160 - (j + 1), by omega, j + 1, rfl, hc, hi'⟩
        · exact Or.inl ⟨hc, hb, ha, hw, hd⟩)
      ⟨0, rfl, hc, hi⟩
  refine hzero.bind fun st ⟨hc, hb, ha, hw, hd⟩ ↦ ?_
  have hwf := wf_body h hb.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hc (match_callS hb.frame)
    fun st' hm hc' ↦ ?_
  obtain ⟨hmid, hmem, hax, hdx⟩ := ok_b2
  have he : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  exact .done _ ⟨(show st'.pc = Labels.label label_16 from hc').trans (label_of_infix hp b5_in_code rfl),
    hb.of_mem (Frame.of_block hb.frame hwf hm hmid slots_le') he, he ▸ ha,
    (fun i hi ↦ by
      rw [he]
      have hbits : i < keccakBits := hi
      simpa only [weightPrefix, wordsPrefix, List.range_zero, List.foldl_nil,
        Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hbits, ite_true, Option.getD_some] using hw i hi),
    (atoms_eq hm hdx (by simp)).trans hd, hm.regs .rax _ hax⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
