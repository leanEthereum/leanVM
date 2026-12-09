module

public import NativeRustcArm.SphincsVerify.Parse.Prologue
public import NativeRustcArm.SphincsVerify.Parse.Open
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1

/-!
# The parse's entry: `b2`

`b2` allocates the last `1104` bytes, copies `pk` and `R` (in two parts for the executor, `b2A`
with `pk`, `b2B` with the raw signature) and sets the openings' loop up: `AtOpen 0` at `b3`.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `b2`'s first 22 directives: allocate, copy `pk`, set registers. -/
def b2A : List Directive := b2.take 22

/-- `b2`'s other directives: copy `R`, set the loop's registers. -/
def b2B : List Directive := b2.drop 22

/-- At `b2A`: the frame, SP at `1104`, `pk` at region 1. -/
def b2aS : SState := init [(25776, true), (36, false)] (.ptr 0 1104) [(.X0, .ptr 1 0)]

/-- At `b2B`: the frame, `R` at region 1. -/
def b2bS : SState := init [(25776, true), (18, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X2, .ptr 1 0), (.X24, .ptr 0 10024)]

end

set_option Elab.async false

sym_block run_b2A := exec b2A b2aS
sym_block run_b2B := exec b2B b2bS

public section

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

variable (r : Run)

/-- **The frame and an input buffer** make a well-formed environment, before SP is the base. -/
theorem envG_wf0 [Labels] (hpre : r.Pre) {m : MachineData} (hK : Kept r.m0.dmem m.dmem) {p : BitVec 64}
    {n : Nat} (hmap : Mapped m.dmem p n) (hnw : NoWrap p n)
    (hA : Apart p n (stackBelow r.m0 sphincsStack) sphincsStack) : (r.envG m [(p, n)]).WF := by
  have h := frame_mapped0 r hpre hK (a := 0) (n := 25776) (by decide)
  rw [Run.off_zero] at h
  refine Env.wf_of ⟨h, ⟨hmap, hnw⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at he
  subst he
  have := r.apart_off_ext hpre (a := 0) (n := 25776) (by decide) hA
  rwa [Run.off_zero] at this

variable [NativeRustcArm.Host]

/-- **`b2`**: allocates the last 1104 bytes, copies `pk` and `R`, sets up the openings' loop. -/
theorem b2_spec (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : Probe r 6 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b3Offset ∧ r.AtOpen 0 st.data)
      ⟨m, r.pc NativeRustcArm.Sphincs.SphincsVerify.b2Offset⟩ := by
  obtain ⟨-, hsp, -, h29, h0, h1, h2, hsv, hso, hkp⟩ := h
  have hS : SameOutside r.m0.dmem m.dmem r.StackArea := hso.mono fun _ ↦ saved_area r hpre
  have hka : b2A.IsInfixAt NativeRustcArm.Host.prog (r.k + b2Offset) :=
    (infix_take b2_in_code).trans hp.1 (by decide)
  have hpk := bytesAt_pk r hpre hS
  have hpm : Mapped m.dmem r.pkPtr 36 := fun i hi ↦ by
    rw [hpk i (by rw [r.hpk]; exact hi)]; rfl
  have hwfa := envG_wf0 r hpre hkp hpm (r.pre_pk hpre).2.1 (r.pre_pk hpre).2.2
  have hma : Match (r.envG m [(r.pkPtr, 36)]) b2aS m :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩⟩
      (by
        show _ = r.base + BitVec.ofInt 64 (1104 : Nat)
        rw [ofInt_ofNat]
        have := hsp
        simpa [Run.off] using this)
      ⟨by show (m.regs.getXReg .X0).toBitVec = r.pkPtr + BitVec.ofInt 64 0; rw [h0]; simp [Run.pkPtr]; rfl,
        trivial⟩ trivial trivial trivial
  refine exec_then hka run_b2A hwfa hma fun st1 hm1 hpc1 ↦ ?_
  have hb0 : (r.envG m [(r.pkPtr, 36)]).regions[0]? = some (r.base, 25776) := rfl
  have hout1 := sameOutside_hull hm1 hwfa hb0 (lo := 48) (hi := 92) (by decide) (by decide)
  change SameOutside m.dmem st1.data.dmem (InRange (r.off 48) 44) at hout1
  have hF1 : r.Frame st1.data := by
    refine ⟨?_, ?_, keep r hpre hsv hout1 (Run.length_savedBytes _) (by right; decide) (by decide)
      (by decide), ?_, hkp.trans (hm1.kept hwfa)⟩
    · exact hm1.sp.trans ((Run.eval_ptr0G r (m := m) (rs := [(r.pkPtr, 36)]) 0).trans (Run.off_zero r))
    · exact (hm1.regs .X29 _ rfl).trans h29
    · exact (hS.trans hout1).mono fun p hp ↦ hp.elim id fun h ↦ (r.inRange_off hpre (by decide) h).1
  have hpkA : BytesAt st1.data.dmem (r.off 56) (r.pkBytes.take 16) := by
    have := copy hm1 hb0 (o := 56) (r' := 1) (o' := 0) (n := 16) (by decide) (by decide)
      (bs := r.pkBytes.take 16) (by simp [r.hpk]) (by
        show BytesAt m.dmem (r.pkPtr + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact bytesAt_take hpk 16)
    exact this
  have hpkC : BytesAt st1.data.dmem (r.off 74) (r.pkBytes.drop 18) := by
    have := copy hm1 hb0 (o := 74) (r' := 1) (o' := 18) (n := 18) (by decide) (by decide)
      (bs := r.pkBytes.drop 18) (by simp [r.hpk]) (by
        have h := bytesAt_slice hpk 18 18 (by rw [r.hpk])
        rwa [List.take_of_length_le (by simp [r.hpk])] at h)
    exact this
  have hmsg1 : BytesAt st1.data.dmem (r.off 48) (wordBytes (UInt64.ofBitVec r.msgPtr)) := by
    have := bytesAt_reg hm1 hb0 (o := 48) (by decide) (x := .X1) (by decide)
    have e : (r.envG m [(r.pkPtr, 36)]).regs .X1 = r.msgPtr := by
      show (m.regs.getXReg .X1).toBitVec = _
      rw [h1]; rfl
    rwa [e] at this
  -- the register values after the first part
  have g2 : (st1.data.regs.getXReg .X2).toBitVec = r.sigPtr := by
    rw [hm1.regs .X2 _ rfl]; show (m.regs.getXReg .X2).toBitVec = _; rw [h2]; rfl
  have g20 : (st1.data.regs.getXReg .X20).toBitVec = r.sigPtr := by
    rw [hm1.regs .X20 _ rfl]; show (m.regs.getXReg .X2).toBitVec = _; rw [h2]; rfl
  have g21 : (st1.data.regs.getXReg .X21).toBitVec = (r.off 22544) :=
    (hm1.regs .X21 _ rfl).trans (Run.eval_ptr0G r 22544)
  have g22 : (st1.data.regs.getXReg .X22).toBitVec = (r.off 23840) :=
    (hm1.regs .X22 _ rfl).trans (Run.eval_ptr0G r 23840)
  have g23 : (st1.data.regs.getXReg .X23).toBitVec = (r.off 92) :=
    (hm1.regs .X23 _ rfl).trans (Run.eval_ptr0G r 92)
  have g24 : (st1.data.regs.getXReg .X24).toBitVec = (r.off 10024) :=
    (hm1.regs .X24 _ rfl).trans (Run.eval_ptr0G r 10024)
  have g26 : (st1.data.regs.getXReg .X26).toBitVec = (r.off 10520) :=
    (hm1.regs .X26 _ rfl).trans (Run.eval_ptr0G r 10520)
  -- part B
  have hkb : b2B.IsInfixAt NativeRustcArm.Host.prog (r.k + (b2Offset + 22)) := by
    have := (infix_drop b2_in_code (n := 22) (by decide)).trans hp.1 (by decide)
    rwa [← Nat.add_assoc] at this
  have hsigB : BytesAt st1.data.dmem r.sigPtr (r.sigBytes) := r.sig_bytesAt hpre hF1
  have hwfb : (r.envG st1.data [(r.sigPtr, 18)]).WF := by
    refine r.envG_wf hpre hF1 (fun i hi ↦ ?_) ?_ ?_
    · rw [hsigB i (by rw [r.hsig]; omega)]; rfl
    · have := (r.pre_sig hpre).2.1
      unfold NoWrap at *
      omega
    · have := (r.pre_sig hpre).2.2
      unfold Apart at *
      omega
  have hmb : Match (r.envG st1.data [(r.sigPtr, 18)]) b2bS st1.data :=
    r.match_frameG hpre hF1 (known := [(.X29, .ptr 0 25680), (.X2, .ptr 1 0), (.X24, .ptr 0 10024)])
      ⟨hF1.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 (0 : Nat))
        rw [Run.eval_ptr1G]; rw [g2]; simp,
        by show _ = Sym.eval _ (.ptr 0 ((10024 : Nat) : Int)); rw [Run.eval_ptr0G, g24], trivial⟩
      trivial trivial trivial
  have hpc1' : st1.pc = NativeRustcArm.Host.addrOf (r.k + (b2Offset + 22)) := by
    rw [show st1.pc = _ from hpc1, Nat.add_assoc]; rfl
  refine exec_at hkb run_b2B hwfb hpc1' hmb fun st2 hm2 hpc2 ↦ ?_
  have hb0B : (r.envG st1.data [(r.sigPtr, 18)]).regions[0]? = some (r.base, 25776) := rfl
  have hF2 : r.Frame st2.data :=
    Run.Frame.of_matchG r hpre hF1 hm2 hwfb (by decide) (by decide) (by decide)
  have hR : BytesAt st2.data.dmem (r.off 10024) r.sig.randomizer := by
    have := copy hm2 hb0B (o := 10024) (r' := 1) (o' := 0) (n := 18) (by decide) (by decide)
      (bs := r.sig.randomizer) r.length_randomizer (by
        show BytesAt st1.data.dmem (r.sigPtr + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact bytesAt_take hsigB 18)
    exact this
  have hpkB : BytesAt st2.data.dmem (r.off 72) ((r.pkBytes.drop 16).take 2) := by
    have w := hm2.bytesAt_write hb0B (o := 72) (n := 2) (v := .reg .X10) (by decide)
      (fun i hi ↦ by interval_cases i <;> decide)
    have e10 : (r.envG st1.data [(r.sigPtr, 18)]).regs .X10 =
        (r.envG m [(r.pkPtr, 36)]).load 1 16 2 := hm1.regs .X10 _ rfl
    have hld := Run.bytes_load1 r (m := m) (vars := fun _ ↦ 0) (p := r.pkPtr) (sz := 36) (o := 16)
      (n := 2) (bs := (r.pkBytes.drop 16).take 2) (by
        have h := bytesAt_slice hpk 16 2 (by rw [r.hpk]; omega)
        exact h) (by simp [r.hpk]) (by decide)
    simp only [Sym.eval] at w
    rw [e10, hld] at w
    exact w
  have kA := r.bytesAt_keptG hpre hm2 hwfb (o := 56) (bs := r.pkBytes.take 16) (by simp [r.hpk])
    hpkA (by decide) (by simp [r.hpk]; decide)
  have kC := r.bytesAt_keptG hpre hm2 hwfb (o := 74) (bs := r.pkBytes.drop 18) (by simp [r.hpk])
    hpkC (by decide) (by simp [r.hpk]; decide)
  have kM := r.bytesAt_keptG hpre hm2 hwfb (o := 48) (bs := wordBytes (UInt64.ofBitVec r.msgPtr))
    (by simp [length_wordBytes]) hmsg1 (by decide) (by simp [length_wordBytes]; decide)
  have hpkAll : BytesAt st2.data.dmem (r.off 56) r.pkBytes := by
    have c1 := bytesAt_cat (r := r) (o := 72) (n := 2) (p := (r.pkBytes.drop 16).take 2)
      (q := r.pkBytes.drop 18) (by simp [r.hpk]) hpkB kC
    have c2 := bytesAt_cat (r := r) (o := 56) (n := 16) (p := r.pkBytes.take 16)
      (q := (r.pkBytes.drop 16).take 2 ++ r.pkBytes.drop 18) (by simp [r.hpk]) kA c1
    rwa [show r.pkBytes.take 16 ++ ((r.pkBytes.drop 16).take 2 ++ r.pkBytes.drop 18) = r.pkBytes by
      rw [show r.pkBytes.drop 18 = (r.pkBytes.drop 16).drop 2 by simp [List.drop_drop],
        List.take_append_drop, List.take_append_drop]] at c2
  have hpc' : st2.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b3Offset := by
    have h := hpc2
    simp only [PcOk] at h
    rw [h]
    have e : r.k + (b2Offset + 22) + b2B.length = r.k + NativeRustcArm.Sphincs.SphincsVerify.b3Offset := by
      have h1 : b2Offset = 14 := rfl
      have h2 : NativeRustcArm.Sphincs.SphincsVerify.b3Offset = 47 := rfl
      have h3 : b2.length = 33 := rfl
      simp only [b2B, List.length_drop, h1, h2, h3]
    rw [e]; rfl
  refine .done _ ⟨hpc', hF2, ⟨hpkAll, kM, hR, fun i hi ↦ by simp [Run.openPre] at hi⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hm2.regs .X19 _ rfl).trans rfl
  · exact (hm2.regs .X20 _ rfl).trans g20
  · exact (hm2.regs .X21 _ rfl).trans g21
  · exact (hm2.regs .X22 _ rfl).trans g22
  · exact (hm2.regs .X23 _ rfl).trans g23
  · exact (hm2.regs .X24 _ rfl).trans (Run.eval_ptr0G r 10024)
  · exact (hm2.regs .X25 _ rfl).trans (Run.eval_ptr1G r 108)
  · exact (hm2.regs .X26 _ rfl).trans g26
  · exact (hm2.regs .X27 _ rfl).trans (Run.eval_ptr1G r 5562)
  · exact (hm2.regs .X28 _ rfl).trans rfl

/-- **The parse's first part**: from the entry, `AtOpen 0` at `b3`. -/
theorem prologue_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b3Offset ∧ r.AtOpen 0 st.data)
      ⟨r.m0, r.pc NativeRustcArm.Sphincs.SphincsVerify.b0Offset⟩ := by
  refine Eventually.bind (b0_spec r hp hpre) fun st ⟨hpc, h0⟩ ↦ ?_
  have hloop := loop (tr := step1 NativeRustcArm.Host.exe)
    (Q := fun st : MachineState ↦
      st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b2Offset ∧ Probe r 6 st.data)
    (fun n st ↦ ∃ t, t ≤ 5 ∧ n = 5 - t ∧
      st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b1Offset ∧ Probe r t st.data)
    (fun n st ⟨t, ht, hn, hpc, hP⟩ ↦ by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc hn
      exact b1_spec r hp hpre ht hP)
    (n := 5) (s := st) ⟨0, by decide, rfl, hpc, h0⟩
  refine Eventually.bind hloop fun st ⟨hpc, h6⟩ ↦ ?_
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact b2_spec r hp hpre h6

end

end NativeRustcArm.SphincsVerifyProof.Parse
