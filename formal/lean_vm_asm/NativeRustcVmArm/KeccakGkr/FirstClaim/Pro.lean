module

public import NativeRustcVmArm.KeccakGkr.FirstClaim.Keep

/-! `first_claim` saves the arguments and zeros the 1600 bit weights four at a time. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

abbrev weightsPrefix (output : Array EW) (n : Nat) : Array EW :=
  wordsPrefix (Array.replicate keccakBits 0) n outputWordWindows
    (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ output.getD w 0)

/-- The state before reading output word `w`. -/
structure WInv (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  index : st.regs.X22.toBitVec = BitVec.ofNat 64 w
  one : st.regs.X21.toBitVec = 1#64
  weights : ElemsAt st.dmem (wtsA m0) ((weightsPrefix output w).getD · 0) 1600

private structure ZInv (m0 : MachineData) (q : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  ptr : st.regs.X8.toBitVec = wtsA m0 + BitVec.ofNat 64 (64 * q + 32)
  rest : st.regs.X9.toBitVec = BitVec.ofNat 64 (1600 - 4 * q)
  zeros : ElemsAt st.dmem (wtsA m0) (fun _ ↦ 0) (4 * q)

private def argSyms : List Sym :=
  [.load 0 944 8, .reg .X5, .reg .X6, .reg .X7, .reg .X3, .reg .X1, .reg .X2, .reg .X0,
    .reg .X4, .load 0 952 8]

private theorem saved_args : ∀ i (hi : i < argSyms.length), ∀ j < 8,
    findWrite 0 (16 + 8 * i + j) (after b0 entryS).mem = some (argSyms[i], j) := by
  decide +kernel

private theorem arg_eval [Labels] (m0 : MachineData) (env : Env) (i : Nat)
    (hi : i < (argWords m0).length)
    (hregs : ∀ r, env.regs r = (m0.regs.getXReg r).toBitVec)
    (hlow : env.load 0 944 8 = (firstCommitted m0).c1.toBitVec)
    (hptr : env.load 0 952 8 = wtsA m0) :
    UInt64.ofBitVec ((argSyms[i]'hi).eval env) = (argWords m0)[i] := by
  have hi' : i < 10 := hi
  interval_cases i <;>
    simp only [argSyms, argWords, List.getElem_cons_zero, List.getElem_cons_succ, Sym.eval,
      hregs, hlow, hptr, UInt64.ofBitVec_toBitVec] <;> rfl

private theorem entry_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 944 := by
  decide +kernel

private theorem zero_mem : ∀ w ∈ (after b1 zeroS).mem, w.r = 0 ∧ w.off + w.n ≤ 64 := by
  decide +kernel

private theorem zero_writes : ∀ j < 4, ∀ i < 8,
    findWrite 0 (16 * j + i) (after b1 zeroS).mem = some (.lit 0, i) ∧
      findWrite 0 (16 * j + 8 + i) (after b1 zeroS).mem = some (.lit 0, i) := by
  decide +kernel

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem zero_step (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {q : Nat} (hq : q < 400) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : ZInv m0 q s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ ZInv m0 (q + 1) s'.data ∧
      s'.pc = Host.addrOf (k + if q + 1 = 400 then b2Offset else b1Offset)) s := by
  let a := wtsA m0 + BitVec.ofNat 64 (64 * q)
  let env := Env.ofMachine s.data [(a, 64)]
  have hw : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hwok := Areas.ok (pre_areas hpre) (Or.inl hw)
  obtain ⟨hm, hn⟩ := sub_ok hwok (o := 64 * q) (n := 64) (by unfold weightsBytes; omega)
  have hwf : env.WF := wf_one (Mapped.kept' hm h.body.kept) hn
  have e : (s.data.regs.getXReg .X8).toBitVec = (Sym.ptr 0 32).eval env := by
    rw [show (s.data.regs.getXReg .X8).toBitVec = _ from h.ptr]
    show _ = a + BitVec.ofNat 64 32
    rw [addr_add_add]
  have hm0 : Match env zeroS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨e, trivial⟩ trivial trivial trivial
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1 hwf hpc hm0 fun s' hm' hpc' ↦ .done _ ?_
  have hchange : ∀ p, Written env (after b1 zeroS) p → InRange a 64 p :=
    fun _ ↦ Written.inRange_le (r := 0) rfl hn (by decide) zero_mem
  rw [after_eq e1] at hchange
  have hchanged : SameOutside s.data.dmem s'.data.dmem (InRange a 64) :=
    fun p hno ↦ hm'.sameOutside hwf p fun hw' ↦ hno (hchange p hw')
  have hwrite : ∀ p, InRange a 64 p → NativeRustcVm.InAny (wsOf m0) p := fun p hp' ↦
    ⟨_, hw, inRange_mono hp' (by change 64 * q + 64 ≤ 25600; omega)⟩
  have hb' : Body m0 s'.data := h.body.write hpre.1 (by decide) slots_le' (wsOff hpre) hm0 hm' hwf
    rfl all_slots (by decide) fun p hp' ↦ hwrite p (hchange p hp')
  have ha' := h.args.keep hpre h.body (n := 0) (o := 0) (k := 0) (by decide) (by decide)
    (by decide) hchanged fun p hp' ↦ Or.inr (Or.inl (hwrite p hp'))
  have hz : ElemsAt s'.data.dmem (wtsA m0) (fun _ ↦ 0) (4 * q + 4) := by
    refine h.zeros.grow (k := 4) ?_ ?_ fun j hj ↦ ?_
    · have hN : (wtsA m0).toNat + 25600 ≤ 2 ^ 64 := hwok.2
      exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hN
    · simpa only [show 16 * (4 * q) = 64 * q by omega] using hchanged
    · have hz' := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := 16 * j) rfl (by omega)
        (after_eq e1 ▸ fun i hi ↦ (zero_writes j hj i hi).1)
        (after_eq e1 ▸ fun i hi ↦ (zero_writes j hj i hi).2)
      change NativeRustcVm.EWAt s'.data.dmem (a + BitVec.ofNat 64 (16 * j)) 0 at hz'
      rw [addr_add_add] at hz'
      simpa only [show 64 * q + 16 * j = 16 * (4 * q + j) by omega] using hz'
  have erest : env.regs .X9 = BitVec.ofNat 64 (1600 - 4 * q) := h.rest
  refine ⟨⟨hb', ha', ?_, ?_, by simpa only [show 4 * (q + 1) = 4 * q + 4 by omega] using hz⟩, ?_⟩
  · have hx := hm'.regs .X8 _ rfl
    show (s'.data.regs.getXReg .X8).toBitVec = _
    rw [hx]
    show a + BitVec.ofNat 64 96 = _
    rw [addr_add_add]
    congr 2
  · have hx := hm'.regs .X9 _ rfl
    show (s'.data.regs.getXReg .X9).toBitVec = _
    rw [hx]
    sym_simp
    rw [erest]
    change BitVec.ofNat 64 (1600 - 4 * q) - 4#64 = BitVec.ofNat 64 (1600 - 4 * (q + 1))
    apply BitVec.eq_of_toNat_eq
    have hL : (BitVec.ofNat 64 (1600 - 4 * q)).toNat = 1600 - 4 * q := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hR : (BitVec.ofNat 64 (1600 - 4 * (q + 1))).toNat = 1600 - 4 * (q + 1) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hL]; change 4 ≤ _; omega), hL, hR]
    change 1600 - 4 * q - 4 = _
    omega
  · simp only [PcOk] at hpc'
    sym_simp at hpc'
    rw [erest] at hpc'
    have he : (BitVec.ofNat 64 (1600 - 4 * q) == 4#64) = decide (q + 1 = 400) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h'; have e' := congrArg BitVec.toNat h'; simp at e'; omega
      · intro h'; have : 1600 - 4 * q = 4 := by omega
        rw [this]
    rw [he] at hpc'
    by_cases hlast : q + 1 = 400
    · simpa [hlast, b1Offset, b2Offset, b1_length, b1Length] using hpc'
    · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc' ⊢
      exact hpc'.trans (hp.label (j := b1Offset) label_1_at)

private theorem zero_loop (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0) :
    ∀ q ≤ 400, ∀ {s : MachineState},
    s.pc = Host.addrOf (k + if q = 400 then b2Offset else b1Offset) → ZInv m0 q s.data →
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b2Offset) ∧ ZInv m0 400 s'.data) s := by
  intro q hq
  induction h : 400 - q generalizing q with
  | zero =>
    have e : q = 400 := by omega
    subst q
    intro s hpc hz
    exact .done _ ⟨by simpa using hpc, hz⟩
  | succ n ih =>
    intro s hpc hz
    have hlt : q < 400 := by omega
    exact (zero_step hp hpre hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hz).bind
      fun _ ⟨hn, hpc'⟩ ↦ ih (q + 1) (by omega) (by omega) hpc' hn

/-- The prologue and zero loop establish the output word loop's first state. -/
theorem prologue (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧ WInv m0 output 0 s'.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let env := Env.ofMachine m0 [(fbA m0, 960)]
  obtain ⟨hmap, hnw⟩ := frame_word_ok hpre
  have hwf : env.WF := wf_one hmap hnw
  have hm0 : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 944) (by decide) rfl, trivial⟩
      (by show _ = fbA m0 + BitVec.ofNat 64 944; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  have e : fbA m0 + BitVec.ofNat 64 944 = m0.regs.SP.toBitVec := BitVec.sub_add_cancel _ _
  have hm16 := Areas.ok (pre_areas hpre) (r := ⟨m0.regs.SP.toBitVec, 16⟩) (Or.inr (by simp))
  have hlow : env.load 0 944 8 = (firstCommitted m0).c1.toBitVec := load_word (by
    show WordAt m0.dmem (fbA m0 + BitVec.ofNat 64 944) _
    rw [e]
    exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.mono hm16.1 (show 8 ≤ 16 by decide)))
  have hptr : env.load 0 952 8 = wtsA m0 := load_word (by
    show WordAt m0.dmem (fbA m0 + BitVec.ofNat 64 952) _
    rw [show 952 = 944 + 8 from rfl, ← addr_add_add, e]
    exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub hm16.1 (show 8 + 8 ≤ 16 by decide)))
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf hm0 fun s1 hm1 hpc1 ↦ ?_
  have hb : Body m0 s1.data := by
    refine ⟨?_, slotsAt_of_writes hm1 (by decide +kernel), ?_, ?_, hm1.kept hwf⟩
    · have h := hm1.sp
      show _ = fbA m0
      simpa only [Sym.eval, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show env.base 0 = fbA m0 from rfl] using h
    · intro r hr hn; exact absurd (all_slots r hr hn) (by simp)
    · intro p hp'
      refine hm1.get?_mem0 hwf fun hw ↦ hp' ⟨stackRegion m0 firstClaimStack, List.mem_cons_self,
        local_inStack hpre.1 (F := 944) (by decide) (lo := 944) (by decide) ?_⟩
      exact Written.inRange_le (r := 0) rfl hnw (by decide) (after_eq e0 ▸ entry_mem) hw
  have ha : Args m0 s1.data := by
    intro i hi
    have hi' : i < 10 := hi
    have hw := Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 16 + 8 * i) rfl (by omega)
      (after_eq e0 ▸ saved_args i hi)
    exact (arg_eval m0 env i hi (fun _ ↦ rfl) hlow hptr) ▸ hw
  have hz : ZInv m0 0 s1.data := by
    refine ⟨hb, ha, ?_, hm1.regs .X9 _ rfl, fun i hi ↦ absurd hi (by omega)⟩
    have hx := hm1.regs .X8 _ rfl
    sym_simp at hx
    rw [hptr] at hx
    exact hx
  refine (zero_loop hp hpre 0 (by decide)
    (by simpa only [PcOk, b0_length, b0Length, b0Offset, b1Offset, Nat.add_zero,
      show ¬ (0 : Nat) = 400 from by decide, ↓reduceIte] using hpc1) hz).bind fun s2 ⟨hpc2, hz2⟩ ↦ ?_
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 ↦ .done _ ?_
  have hb3 := hz2.body.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by decide)
  have hd3 := hm3.dmem_eq (Env.wf_nil _) rfl
  refine ⟨?_, hb3, ?_, hm3.regs .X22 _ rfl, hm3.regs .X21 _ rfl, ?_⟩
  · simp only [PcOk] at hpc3
    exact hpc3.trans (hp.label (j := b4Offset) label_4_at)
  · intro j hj
    rw [hd3]
    exact hz2.args j hj
  · intro i hi
    have h := hz2.zeros i hi
    have he : (weightsPrefix output 0).getD i 0 = 0 := by
      change (Array.replicate 1600 (0 : EW)).getD i 0 = 0
      simp [Array.getD_eq_getD_getElem?, hi]
    dsimp only
    rw [he, hd3]
    exact h

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
