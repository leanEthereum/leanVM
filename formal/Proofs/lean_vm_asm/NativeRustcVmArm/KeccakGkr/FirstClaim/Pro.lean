module

public import NativeRustcVmArm.KeccakGkr.FirstClaim.Keep

/-! `first_claim` saves its register arguments and zeros the 1600 cubic bit weights. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region addr_add_add)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

abbrev weightsPrefix (output : Array EW) (n : Nat) : Array EW :=
  wordsPrefix (Array.replicate keccakBits 0) n outputWordWindows
    (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ output.getD w 0)

/-- The state before reading output word `w`. -/
structure WInv (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  index : st.regs.X8.toBitVec = BitVec.ofNat 64 w
  weights : ElemsAt st.dmem (wtsA m0) ((weightsPrefix output w).getD · 0) 1600

private structure ZInv (m0 : MachineData) (q : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  ptr : st.regs.X9.toBitVec = wtsA m0 + BitVec.ofNat 64 (24 * q)
  rest : st.regs.X8.toBitVec = BitVec.ofNat 64 (24 * (1600 - q))
  zeros : ElemsAt st.dmem (wtsA m0) (fun _ ↦ 0) q

private theorem entry_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 1344 := by
  native_decide

private theorem zero_mem : ∀ w ∈ (after b1 zeroS).mem, w.r = 0 ∧ w.off + w.n ≤ 24 := by
  native_decide

private theorem zero_writes : ∀ i < 8,
    findWrite 0 i (after b1 zeroS).mem = some (.lit 0, i) ∧
    findWrite 0 (8 + i) (after b1 zeroS).mem = some (.lit 0, i) ∧
    findWrite 0 (16 + i) (after b1 zeroS).mem = some (.lit 0, i) := by
  native_decide

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem zero_step (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {q : Nat} (hq : q < 1600) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : ZInv m0 q s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ ZInv m0 (q + 1) s'.data ∧
      s'.pc = Host.addrOf (k + if q + 1 = 1600 then b2Offset else b1Offset)) s := by
  let a := wtsA m0 + BitVec.ofNat 64 (24 * q)
  let env := Env.ofMachine s.data [(a, 24)]
  have hw : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hwok := Areas.ok (pre_areas hpre) (Or.inl hw)
  obtain ⟨hm, hn⟩ := sub_ok hwok (o := 24 * q) (n := 24) (by unfold weightsBytes; omega)
  have hwf : env.WF := wf_one (Mapped.kept' hm h.body.kept) hn
  have hm0 : Match env zeroS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by change s.data.regs.X9.toBitVec = a + 0#64; rw [BitVec.add_zero]; exact h.ptr,
      trivial⟩ trivial trivial trivial
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1 hwf hpc hm0 fun s' hm' hpc' ↦ .done _ ?_
  have hchange : ∀ p, Written env (after b1 zeroS) p → InRange a 24 p :=
    fun _ ↦ Written.inRange_le (r := 0) rfl hn (by native_decide) zero_mem
  rw [after_eq e1] at hchange
  have hchanged : SameOutside s.data.dmem s'.data.dmem (InRange a 24) :=
    fun p hno ↦ hm'.sameOutside hwf p fun hw' ↦ hno (hchange p hw')
  have hwrite : ∀ p, InRange a 24 p → NativeRustcVm.InAny (wsOf m0) p := fun p hh ↦
    ⟨_, hw, inRange_mono hh (by change 24 * q + 24 ≤ 38400; omega)⟩
  have hb' : Body m0 s'.data := h.body.write hpre.1 (by native_decide) slots_le' (wsOff hpre) hm0 hm' hwf
    rfl all_slots (by native_decide) fun p hh ↦ hwrite p (hchange p hh)
  have ha' := h.args.keep hpre h.body (n := 0) (o := 0) (k := 0) (by native_decide) (by native_decide)
    (by native_decide) hchanged fun p hh ↦ Or.inr (Or.inl (hwrite p hh))
  have hz : ElemsAt s'.data.dmem (wtsA m0) (fun _ ↦ 0) (q + 1) := by
    refine h.zeros.grow (k := 1) ?_ hchanged fun j hj ↦ ?_
    · exact Nat.le_trans (Nat.add_le_add_left (show 24 * (q + 1) ≤ 38400 by omega) _) hwok.2
    · have hzero := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := 0) rfl (by native_decide)
        (fun i hi ↦ by rw [Nat.zero_add, ← after_eq e1]; exact (zero_writes i hi).1)
        (after_eq e1 ▸ fun i hi ↦ (zero_writes i hi).2.1)
        (after_eq e1 ▸ fun i hi ↦ (zero_writes i hi).2.2)
      have : j = 0 := by omega
      subst j
      simpa only [Nat.add_zero, BitVec.add_zero] using
        (show NativeRustcVm.EWAt s'.data.dmem (a + 0#64) 0 from hzero)
  have erest : env.regs .X8 = BitVec.ofNat 64 (24 * (1600 - q)) := h.rest
  have rest_sub : BitVec.ofNat 64 (24 * (1600 - q)) - 24#64 =
      BitVec.ofNat 64 (24 * (1600 - (q + 1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub_ofNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨hb', ha', ?_, ?_, hz⟩, ?_⟩
  · have hx := hm'.regs .X9 _ rfl
    change s'.data.regs.X9.toBitVec = _ at hx ⊢
    rw [hx]
    change a + 24#64 = _
    rw [addr_add_add, show 24 * q + 24 = 24 * (q + 1) by omega]
  · have hx := hm'.regs .X8 _ rfl
    change s'.data.regs.X8.toBitVec = _ at hx ⊢
    rw [hx]
    sym_simp
    rw [erest, rest_sub]
  · simp only [PcOk] at hpc'
    sym_simp at hpc'
    rw [erest] at hpc'
    have he : (BitVec.ofNat 64 (24 * (1600 - q)) == 24#64) = decide (q + 1 = 1600) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro hh
        have e := congrArg BitVec.toNat hh
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
        change _ = 24 at e
        omega
      · intro hh
        rw [show 24 * (1600 - q) = 24 by omega]
    rw [he] at hpc'
    by_cases hlast : q + 1 = 1600
    · simpa [hlast, b1Offset, b2Offset, b1_length, b1Length] using hpc'
    · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc' ⊢
      exact hpc'.trans (hp.label (j := b1Offset) label_1_at)

private theorem zero_loop (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0) :
    ∀ q ≤ 1600, ∀ {s : MachineState},
    s.pc = Host.addrOf (k + if q = 1600 then b2Offset else b1Offset) → ZInv m0 q s.data →
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b2Offset) ∧ ZInv m0 1600 s'.data) s := by
  intro q hq
  induction h : 1600 - q generalizing q with
  | zero =>
    have e : q = 1600 := by omega
    subst q
    intro s hpc hz
    exact .done _ ⟨by simpa using hpc, hz⟩
  | succ n ih =>
    intro s hpc hz
    have hlt : q < 1600 := by omega
    exact (zero_step hp hpre hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hz).bind
      fun _ ⟨hn, hpc'⟩ ↦ ih (q + 1) (by omega) (by omega) hpc' hn

/-- The prologue and zero loop establish the output word loop's first state. -/
theorem prologue (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧ WInv m0 output 0 s'.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let env := Env.ofMachine m0 [(fbA m0, 1344)]
  obtain ⟨hmap, hnw⟩ := frame_word_ok hpre
  have hwf : env.WF := wf_one hmap hnw
  have hm0 : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, trivial⟩
      (by show _ = fbA m0 + BitVec.ofNat 64 1344; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf hm0 fun s1 hm1 hpc1 ↦ ?_
  have hb : Body m0 s1.data := by
    refine ⟨?_, slotsAt_of_writes hm1 (by native_decide), ?_, ?_, hm1.kept hwf⟩
    · have h := hm1.sp
      show _ = fbA m0
      simpa only [Sym.eval, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show env.base 0 = fbA m0 from rfl] using h
    · intro r hr hn; exact absurd (all_slots r hr hn) (by simp)
    · intro p hh
      refine hm1.get?_mem0 hwf fun hw ↦ hh ⟨stackRegion m0 firstClaimStack, List.mem_cons_self,
        local_inStack hpre.1 (F := 1344) (by native_decide) (lo := 1344) (by native_decide) ?_⟩
      exact Written.inRange_le (r := 0) rfl hnw (by native_decide) (after_eq e0 ▸ entry_mem) hw
  have ha : Args m0 s1.data := slotsAt_of_writes hm1 (by native_decide)
  have hz : ZInv m0 0 s1.data :=
    ⟨hb, ha, by
      change s1.data.regs.X9.toBitVec = m0.regs.X7.toBitVec + 0#64
      rw [BitVec.add_zero]
      exact hm1.regs .X9 _ rfl,
      hm1.regs .X8 _ rfl, fun i hi ↦ absurd hi (by omega)⟩
  refine (zero_loop hp hpre 0 (by native_decide)
    (by simpa only [PcOk, b0_length, b0Length, b0Offset, b1Offset, Nat.add_zero,
      show ¬ (0 : Nat) = 1600 from by native_decide, ↓reduceIte] using hpc1) hz).bind fun s2 ⟨hpc2, hz2⟩ ↦ ?_
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 ↦ .done _ ?_
  have hb3 := hz2.body.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd3 := hm3.dmem_eq (Env.wf_nil _) rfl
  refine ⟨?_, hb3, ?_, ?_, ?_⟩
  · exact hpc3.trans (hp.label (j := b4Offset) label_3_at)
  · intro p hp'
    rw [hd3]
    exact hz2.args p hp'
  · exact (hm3.regs .X8 _ rfl).trans hz2.rest
  · intro i hi
    dsimp only
    rw [hd3, show (weightsPrefix output 0).getD i 0 = 0 by
      change (Array.replicate 1600 (0 : EW)).getD i 0 = 0
      simp [Array.getD_eq_getD_getElem?, hi]]
    exact hz2.zeros i hi

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
