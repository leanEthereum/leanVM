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
  weights : ElemsAt st.dmem (wA m0) (fun _ ↦ 0) (5 * j)
  rdx : reg st .rdx = wA m0
  rax : reg st .rax = BitVec.ofNat 64 (72 + 80 * j)
  j_lt : j < 320

/-- Before processing word `j`, the weights contain the first `j` words' contributions. -/
def weightPrefix (words : Array EW) (j : Nat) : Array EW :=
  wordsPrefix (Array.replicate keccakBits 0) j outputWordWindows
    (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ words.getD w 0)

structure WordInv (m0 : MachineData) (words : Array EW) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : ArgLocals m0 st.dmem
  w : ElemsAt st.dmem (wA m0) ((weightPrefix words j).getD · 0) 1600
  rdx : reg st .rdx = wA m0
  rcx : reg st .rcx = BitVec.ofNat 64 j

end

public section

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

private theorem prologue (hp : Placed code k) (h : PreOk inst segment outputWeights m0) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 0 s'.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let env := frameEnv m0 m0 896 [(argA m0, 32)] (fun _ ↦ 0) 0
  have hwf : env.WF := wf_body h (fun _ h ↦ h)
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
      ⟨arg_alias 0, arg_alias 1, arg_alias 2, arg_alias 3, trivial⟩
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm
    fun st hm' hpc ↦ ?_
  obtain ⟨hpro, hws, hspill, hrdx, hrax⟩ := ok_b0
  have hf : Frame m0 896 slots 8 st.data :=
    Frame.of_prologue Frame.entry hwf hm' hpro slots_le' (by decide)
  have hs := sameOutside_low hwf hm' (r := 0) rfl (by decide) hws
  have hb : Body m0 st.data :=
    ⟨hf, NativeRustcVm.Transcript.SameOutside.mono hs fun _ hq ↦ frame_out h hq⟩
  have spill : ∀ p ∈ spills, NativeRustcVm.WordAt st.data.dmem (off (fbA m0) p.1)
      (UInt64.ofBitVec (reg m0 p.2)) := fun p hp' ↦
    wordAt_write hm' (r := 0) (o := p.1) (v := .reg p.2) rfl
      (spills_fit p hp') (hspill p hp')
  refine .done _ ⟨?_, hb, ⟨spill (16,.rdi) (by simp [spills]), spill (32,.rcx) (by simp [spills]),
    spill (40,.rsi) (by simp [spills]), spill (48,.r9) (by simp [spills]),
    spill (56,.rdx) (by simp [spills]), spill (64,.r8) (by simp [spills])⟩,
    (fun _ hi ↦ by omega), ?_, hm'.regs .rax _ hrax, by decide⟩
  · simp only [PcOk] at hpc
    exact hpc.trans (by rw [Nat.add_assoc, b0_next])
  · exact (hm'.regs .rdx _ hrdx).trans (load_arg h (fun _ _ ↦ rfl) (i := 3) (by decide))

private theorem zero_step (hp : Placed code k) (h : PreOk inst segment outputWeights m0)
    {j : Nat} {st : MachineState} (hc : st.pc = Host.addrOf (k + b1Offset))
    (hi : ZeroInv m0 j st.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ j + 1 = 320 ∧ Body m0 s'.data ∧
        ArgLocals m0 s'.data.dmem ∧ ElemsAt s'.data.dmem (wA m0) (fun _ ↦ 0) 1600 ∧
        reg s'.data .rdx = wA m0)) st := by
  let a := off (wA m0) (80 * j)
  let env := frameEnv m0 st.data 896 [(argA m0, 32), (a, 80)] (fun _ ↦ 0) 0
  have hn := nums h
  have hj := hi.j_lt
  have hw := hn.w
  have hr := hn.r2
  have ha : a.toNat = (wA m0).toNat + 80 * j := toNat_off (by omega)
  have hab := argA_toNat h
  have hfb := fbA_toNat h
  have := hn.r1
  have hmapped : NativeRustcVm.Mapped m0.dmem (wA m0) 25600 :=
    (Areas.ok h.areas (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
  have hwf : env.WF := by
    refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; decide)) hi.body.frame.kept,
      frame_noWrap h.st (by rw [stack_eq]; decide)⟩ (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨Mapped.keeps h.args.1 hi.body.frame.kept, by show (argA m0).toNat + 32 ≤ _; omega⟩
      · exact ⟨Mapped.keeps (mapped_off hmapped (by omega)) hi.body.frame.kept,
          by show a.toNat + 80 ≤ _; omega⟩
    · have hframeArgs : NativeRustcVm.Apart (fbA m0) 904 (argA m0) 32 := Or.inl (by omega)
      have hframeA : NativeRustcVm.Apart (fbA m0) 904 a 80 := by
        unfold NativeRustcVm.Apart
        rcases hn.ws with h' | h' <;> omega
      have hargsA : NativeRustcVm.Apart (argA m0) 32 a 80 := by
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
    change reg st.data .rdx + reg st.data .rax = a + 72#64
    rw [hi.rdx, hi.rax]
    change _ = (wA m0 + BitVec.ofNat 64 (80 * j)) + _
    rw [BitVec.add_assoc, ← add_ofNat', BitVec.add_comm (72#64)]
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf nofun hc hm fun st' hm' hc' ↦ ?_
  obtain ⟨hmid, hwi, hz, hax, hdx⟩ := ok_b1
  have hf := Frame.of_block hi.body.frame hwf hm' hmid slots_le'
  have hs : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange a 80) :=
    sameOutside_region hwf hm' (r := 2) rfl (fun w hw' ↦ by
      obtain ⟨hr, hl, hh⟩ := withinR_spec hwi w hw'; exact ⟨hr, hl, hh⟩)
  have hin : ∀ q, NativeRustcVm.InRange a 80 q → NativeRustcVm.InRange (wA m0) 25600 q :=
    fun _ hq ↦ off_in (by unfold NativeRustcVm.NoWrap; omega) (by omega) hq
  have hb : Body m0 st'.data :=
    ⟨hf, fun q hq ↦ (hs q fun hq' ↦ hq (Or.inr (Or.inl (hin q hq')))).trans (hi.body.same q hq)⟩
  have kp {o : Nat} {w : UInt64} (ho : o + 8 ≤ 904)
      (hword : NativeRustcVm.WordAt st.data.dmem (off (fbA m0) o) w) :
      NativeRustcVm.WordAt st'.data.dmem (off (fbA m0) o) w :=
    keep_off_w h (o := 80 * j) (n := 80) (by omega) hs
      (by rw [NativeRustcVm.length_wordBytes, fb_off h (by omega)]; omega) hword
  have hargs : ArgLocals m0 st'.data.dmem := ⟨kp (by decide) hi.args.out, kp (by decide) hi.args.seg,
    kp (by decide) hi.args.ip, kp (by decide) hi.args.ov, kp (by decide) hi.args.il,
    kp (by decide) hi.args.wp⟩
  have hz' {q : Nat} (hq : q < 10) : ∀ i < 8,
      findWrite 2 (8 * q + i) (after b1 zeroS).mem = some (.lit 0, i) := by
    intro i h'i
    simpa only [Nat.zero_add] using beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hz q (List.mem_range.mpr hq)) i (List.mem_range.mpr h'i))
  have hznew : ∀ u < 5, NativeRustcVm.EWAt st'.data.dmem (off (wA m0) (16 * (5 * j + u))) 0 := by
    intro u hu
    have e : off a (16 * u) = off (wA m0) (16 * (5 * j + u)) := by
      dsimp only [a]; rw [NativeRustcVm.Transcript.off_off]; congr 1; omega
    rw [← e]
    exact Match.ewAt_write hm' (r := 2) (o := 16 * u) (v0 := .lit 0) (v1 := .lit 0) rfl
      (by omega) (by simpa only [show 8 * (2 * u) = 16 * u by omega] using hz' (q := 2 * u) (by omega))
      (by simpa only [show 8 * (2 * u + 1) = 16 * u + 8 by omega] using hz' (q := 2 * u + 1) (by omega))
  have hw' : ElemsAt st'.data.dmem (wA m0) (fun _ ↦ 0) (5 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact ElemsAt.grow hi.weights (by omega) (by simpa only [show 16 * (5 * j) = 80 * j by omega] using hs) hznew
  have hd : reg st'.data .rdx = wA m0 := (atoms_eq hm' hdx (by simp)).trans hi.rdx
  have ev : nextZero.eval env = BitVec.ofNat 64 (72 + 80 * (j + 1)) := by
    unfold nextZero
    change (80#64 + reg st.data .rax) = _
    rw [hi.rax]
    rw [add_ofNat', show 80 + (72 + 80 * j) = 72 + 80 * (j + 1) by omega]
  have hlit : (Sym.lit 25672).eval env = BitVec.ofNat 64 25672 := rfl
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, ev, hlit,
    beq_ofNat (by omega : 72 + 80 * (j+1) < 2^64) (by decide : 25672 < 2^64)] at hc'
  by_cases hend : j + 1 = 320
  · rw [decide_eq_true (show 72 + 80 * (j + 1) = 25672 by omega)] at hc'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc'
    exact .done _ (Or.inr ⟨hc'.trans (by rw [Nat.add_assoc, b1_next]), hend, hb, hargs,
      by simpa only [hend] using hw', hd⟩)
  · rw [decide_eq_false (show ¬ 72 + 80 * (j + 1) = 25672 by omega)] at hc'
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
      ElemsAt s'.data.dmem (wA m0) (fun _ ↦ 0) 1600 ∧ reg s'.data .rdx = wA m0) st :=
    loop (fun n (s : MachineState) ↦ ∃ j, n = 320 - j ∧
        s.pc = Host.addrOf (k + b1Offset) ∧ ZeroInv m0 j s.data)
      (fun _ s ⟨j, hn, hs, hj⟩ ↦ (zero_step hp h hs hj).mono fun s' hs ↦ by
        rcases hs with ⟨hc, hi'⟩ | ⟨hc, -, hb, ha, hw, hd⟩
        · have := hj.j_lt
          exact Or.inr ⟨320 - (j + 1), by omega, j + 1, rfl, hc, hi'⟩
        · exact Or.inl ⟨hc, hb, ha, hw, hd⟩)
      ⟨0, rfl, hc, hi⟩
  refine hzero.bind fun st ⟨hc, hb, ha, hw, hd⟩ ↦ ?_
  have hwf := wf_body h hb.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hc (match_callS hb.frame)
    fun st' hm hc' ↦ ?_
  obtain ⟨hmid, hmem, hcx, hdx⟩ := ok_b2
  have he : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  exact .done _ ⟨(show st'.pc = Labels.label label_3 from hc').trans (label_of_infix hp b5_in_code rfl),
    hb.of_mem (Frame.of_block hb.frame hwf hm hmid slots_le') he, he ▸ ha,
    (fun i hi ↦ by
      rw [he]
      have hbits : i < keccakBits := hi
      simpa only [weightPrefix, wordsPrefix, List.range_zero, List.foldl_nil,
        Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hbits, ite_true, Option.getD_some] using hw i hi),
    (atoms_eq hm hdx (by simp)).trans hd, hm.regs .rcx _ hcx⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
