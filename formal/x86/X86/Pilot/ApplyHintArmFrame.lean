module

public import X86.Pilot.ApplyHintArmFrameWalks
public import X86.Pilot.GPowNoteGoi
public import X86.Cfg.Tac2

/-!
# `cpu::execute::apply_hint`, arm 0 (`FrameAddress`)

`RHint::FrameAddress { offset } => g.note(cell_at(fp, offset)? as usize)`: past `MAX_CELLS` the
`Fault::OutOfMemory` tail (`oom`); else `GPow::note(g, fp + offset)` (`GPowN`) and `Ok(())`. `note` may free the
`GPow`'s blocks, so the postcondition keeps the callee-saved registers and DF, not every byte of data memory.
-/

namespace X86.Pilot.ApplyHint.Frame

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX

@[expose] public section

def noteL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4note"

theorem notIn_win {a q V : BitVec 64} {n k : Nat} (hA : Apart a n V k) (ha : NoWrap a n)
    (h1 : V.toNat ≤ q.toNat) (h2 : q.toNat < V.toNat + k) : ¬InRange a n q := by
  unfold Apart at hA
  rw [inRange_iff ha]
  omega

theorem apart_sub {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *
  omega

theorem empty_notIn {a q : BitVec 64} : ¬InRange a 0 q := fun h => Nat.not_lt_zero _ h

variable [AllocModel]

/-- Arm 0's own precondition: the hint's first 8 bytes (`Print.BP`); RSP `8 mod 16`; the stack `note` uses below the
frame data memory, not wrapping, apart from the registry; a `GPowOk` at RCX apart from it; the maps' lengths
`note` needs. -/
structure BP (m : MachineData) : Prop where
  hint : Print.BP m
  sp : stack + 520 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 520 m) (stack + 528)
  wNw : NoWrap (W 520 m) (stack + 528)
  wG : Apart (W 520 m) (stack + 528) base size
  gp : GPowOk m.dmem (reg m .rcx)
  aw : Away m.dmem (reg m .rcx) (W 520 m) (stack + 528)
  cl : mL m.dmem (reg m .rcx + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (reg m .rcx + BitVec.ofNat 64 24) < 2 ^ 37

/-- The postcondition: below `MAX_CELLS`, `Ok(())` and the memory `note(g, fp + offset)` leaves, called from a
machine whose memory is the entry's outside the stack; past it, `Err` and a box holding `Fault::OutOfMemory`; the
callee-saved registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (Print.cP m < 2 ^ 28 → reg m' .rax = 0 ∧ ∃ d d' : MachineData, reg d .rdi = reg m .rcx ∧
      (reg d .rsi).toNat = Print.cP m ∧ SameOutside m.dmem d.dmem (InRange (W 224 m) (stack + 224)) ∧
      Kept m.dmem d.dmem ∧ GPowN.Pre d ∧ GPowN.Post d d' ∧ SameOutside d'.dmem m'.dmem (fun _ => False)) ∧
    (2 ^ 28 ≤ Print.cP m → BoxAt m m' (reg m' .rax) 6 ∧ Kept m.dmem m'.dmem) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

variable [XHostV]

/-- **Arm 0**: `FrameAddress` notes its cell's power. -/
theorem body {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post) : BodyOk k 0 BP Q := by
  intro m hpre hbp0 st ha
  have hbp := hbp0.hint
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hfh := hbp.fh
  have hhn := hbp.hNw
  unfold Apart at hfh
  unfold NoWrap at hhn
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 8)] (fun _ => 0) (Host.addrOf (k + 22)).toBitVec
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept ha.cf.kept
  have hHm : Mapped st.data.dmem (reg m .rdi) 8 := hbp.hMap.of_kept ha.cf.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hbp.hNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hbp.fh)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E Print.SP st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have e160 := frame_nat hBn (o := 160) (by decide)
  have hcell : (Sym.load 1 4 4).eval E = Print.cellOf m := by
    show E.load 1 4 4 = _
    rw [load_eqN (r := 1) rfl hHm (by decide)]
    unfold Print.cellOf
    exact ha.frame.wordN fun i hi hx => by
      rw [inRange_iff (by omega), e160, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hcv : (Print.cS.eval E).toNat = Print.cP m :=
    Print.cS_eval (Print.wordN4_lt (hbp.hMap.shift (o := 4) (n' := 4) (by decide))) hcell ha.r14
  ok_split wA_ok0 with hsp0 hww0 hr0
  ok_split wA_ok1 with hsp1' hdi1' hsi1' hww1 hr1
  refine walk_then hp wA hwf (by walk_ret) ha.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have hge : 2 ^ 28 ≤ Print.cP m := by
      have h : Print.gtS.eval E = true := hc.1
      rw [Print.gt_eval hcv] at h
      exact of_decide_eq_true h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hcf1 : CallFrame m (R 208 m) (ws m) st1.data :=
      ha.cf.walk hm1 hwf hww0 (r := 0) (sz := 216) rfl rfl fun q hq => by simp at hq
    have hk1 : Kept m.dmem st1.data.dmem := ha.cf.kept.trans (hm1.kept hwf)
    have fr1 : SameOutside m.dmem st1.data.dmem (InRange (W 224 m) (stack + 224)) :=
      (ha.frame.trans hf1).mono fun q h => h.elim (inW hs (o := 160) (n := 48) (by decide)) False.elim
    refine Eventually.mono (oom hp hfault hs hpc1 ((hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8)) hcf1)
      fun st' ⟨hpc', hsp', ho⟩ => ⟨hpc', hsp', fun h => absurd h (by omega), fun _ => ⟨ho.box hs hk1 fr1,
        ho.2.2.2.2.2.2.2.1⟩, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
  · have hlt : Print.cP m < 2 ^ 28 := by
      have h : Print.gtS.eval E = false := hc.1
      rw [Print.gt_eval hcv] at h
      exact Nat.lt_of_not_le (of_decide_eq_false h)
    have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ hsp1').trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = reg m .rcx := (hm1.regs .rdi _ hdi1').trans (ha.kept .rcx (by simp [keptE]))
    have hsi1 : (reg st1.data .rsi).toNat = Print.cP m := (congrArg BitVec.toNat (hm1.regs .rsi _ hsi1')).trans hcv
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 216) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hk1m : Kept m.dmem st1.data.dmem := ha.cf.kept.trans hk1
    have hcf1 : CallFrame m (R 208 m) (ws m) st1.data :=
      ha.cf.walk hm1 hwf hww1 (r := 0) (sz := 216) rfl rfl fun q hq hne => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact absurd rfl hne
    have fr1 : SameOutside m.dmem st1.data.dmem (InRange (W 224 m) (stack + 224)) :=
      (ha.frame.trans hf1).mono fun q h => h.elim (inW hs (o := 160) (n := 48) (by decide)) (inW0 hs (by decide))
    have sp := hbp0.sp
    have hW5 : (W 520 m).toNat = (rspOf m).toNat - (stack + 520) := toNat_below sp
    have top : (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
      have := hbp0.wNw
      unfold NoWrap at this
      rw [hW5] at this
      omega_only [this, sp]
    have eWN : (GPowN.WN st1.data).toNat = (rspOf m).toNat - (stack + 520) := by
      unfold GPowN.WN
      rw [hsp1, toNat_below (x := R 208 m) (c := stack + 312) (by rw [hR]; omega_only [sp]), hR]
      omega_only [sp]
    have hfW : SameOutside m.dmem st1.data.dmem (InRange (W 520 m) (stack + 528)) := fr1.mono fun q h => by
      rw [inRange_iff (x := W 224 m) (n := stack + 224) (by rw [hW]; omega_only [sp, top]), hW] at h
      rw [inRange_iff (x := W 520 m) (n := stack + 528) (by rw [hW5]; omega_only [sp, top]), hW5]
      omega_only [h, sp]
    have gp := hbp0.gp
    have aw := hbp0.aw
    obtain ⟨gp1, eP, eC, -, -, -, eiP, -, ecP⟩ := GPowN.GPowOk.frame gp aw hbp0.wNw hbp0.wG hfW hk1m
    have hhw : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (reg m .rcx + BitVec.ofNat 64 o) =
        word m.dmem (reg m .rcx + BitVec.ofNat 64 o) := fun o ho => hfW.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (i := o + i) aw.hs gp.sNw hbp0.wNw (by omega)
    have eN24 : mN st1.data.dmem (reg m .rcx + BitVec.ofNat 64 24) = mN m.dmem (reg m .rcx + BitVec.ofNat 64 24) := by
      unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
    have eN56 : mN st1.data.dmem (reg m .rcx + BitVec.ofNat 64 56) = mN m.dmem (reg m .rcx + BitVec.ofNat 64 56) := by
      unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
    have eL24 : mL st1.data.dmem (reg m .rcx + BitVec.ofNat 64 24) = mL m.dmem (reg m .rcx + BitVec.ofNat 64 24) := by
      unfold mL; rw [← add_ofNat_add, hhw _ (by decide)]
    have eL56 : mL st1.data.dmem (reg m .rcx + BitVec.ofNat 64 56) = mL m.dmem (reg m .rcx + BitVec.ofNat 64 56) := by
      unfold mL; rw [← add_ofNat_add, hhw _ (by decide)]
    have h1 : (W 520 m).toNat ≤ (GPowN.WN st1.data).toNat := by rw [hW5, eWN]; exact Nat.le_refl _
    have h2 : (GPowN.WN st1.data).toNat + (stack + 320) ≤ (W 520 m).toNat + (stack + 528) := by
      rw [hW5, eWN]; omega_only [sp]
    have hsf : GPowX.selfOf st1.data = reg m .rcx := hdi1
    have hP : GPowN.Pre st1.data := by
      obtain ⟨wm, wn⟩ := part_ok hbp0.wMap hbp0.wNw hk1m h1 h2
      have al := hbp0.al
      refine ⟨by rw [hsp1, hR]; omega_only [sp], by rw [hsp1, hR]; omega_only [al, sp], wm, wn,
        (apart_sub hbp0.wG.symm h1 h2).symm, hm1.df.trans (ha.cf.df.trans hs.df), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsf]; exact gp1
      · rw [hsf]
        refine ⟨apart_sub aw.hs h1 h2, by rw [eP, eC]; exact apart_sub aw.hp h1 h2, fun hn => ?_, fun hn => ?_⟩
        · rw [eiP, eN24]; exact apart_sub (aw.hi (by rwa [eN24] at hn)) h1 h2
        · rw [ecP, eN56]; exact apart_sub (aw.hc (by rwa [eN56] at hn)) h1 h2
      · unfold GPowX.upOf; rw [hsi1]; omega_only [hlt]
      · rw [hsf, eL56]; exact hbp0.cl
      · rw [hsf, eL24]; exact hbp0.il
    have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm.of_kept hk1
    refine call_leaf hpc1 hnote hP fun st2 hpc2 hsp2 hq => ?_
    have hq' := hq
    obtain ⟨-, -, -, -, -, -, -, -, gl, hcs, hdf⟩ := hq
    have hfr : ∀ o < 216, ¬GPowN.ChgN st1.data.dmem (GPowX.selfOf st1.data) (GPowN.WN st1.data) (stack + 312)
        (R 208 m + BitVec.ofNat 64 o) := fun o ho h => by
      have eo : (R 208 m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 208 + o := by
        rw [toNat_add_ofNat _ _ (by rw [hR]; omega_only [sp, top, ho]), hR]
      have q1 : (W 520 m).toNat ≤ (R 208 m + BitVec.ofNat 64 o).toNat := by rw [eo, hW5]; omega_only [sp]
      have q2 : (R 208 m + BitVec.ofNat 64 o).toNat < (W 520 m).toNat + (stack + 528) := by
        rw [eo, hW5]; omega_only [sp, ho, top]
      rw [hsf] at h
      rcases h with h | ((h | h) | h) | h | h | h
      · exact notIn_win aw.hs gp.sNw q1 q2 h
      · rw [eP, eC] at h; exact notIn_win aw.hp gp.pNw q1 q2 h
      · by_cases hn : mN m.dmem (reg m .rcx + BitVec.ofNat 64 56) = 0
        · rw [eN56, hn, Nat.mul_zero] at h; exact empty_notIn h
        · rw [ecP, eN56] at h; exact notIn_win (aw.hc hn) (gp.crs.tbl hn).2.1 q1 q2 h
      · unfold GPowN.FrI at h
        by_cases hn : mN m.dmem (reg m .rcx + BitVec.ofNat 64 24) = 0
        · rw [eN24, hn, Nat.mul_zero] at h; exact empty_notIn h
        · rw [eiP, eN24] at h; exact notIn_win (aw.hi hn) (gp.idx.tbl hn).2.1 q1 q2 h
      · exact notIn_win hbp0.wG.symm base_nw q1 q2 h
      · rw [inRange_iff (x := GPowN.WN st1.data) (n := stack + 312) (by rw [eWN]; omega_only [sp, top]), eWN, eo]
          at h
        omega_only [h, sp]
      · have := hBm1 o ho
        rw [h] at this
        exact absurd this (by decide)
    have hBm2 : Mapped st2.data.dmem (R 208 m) 216 := fun i hi => by
      rw [gl.so _ (hfr i hi)]; exact hBm1 i hi
    have hw2 : ∀ p ∈ ws m, word st2.data.dmem (R 208 m + BitVec.ofNat 64 p.1) = p.2 := fun p hp => by
      obtain ⟨-, o1, o2⟩ := wnat hs hp (j := 0) (by decide)
      refine (gl.so.word fun i hi => ?_).trans (hcf1.words p hp)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr (p.1 + i) (by omega)
    have hw2' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws m →
        word st2.data.dmem (R 208 m + BitVec.ofNat 64 o) = v :=
      fun {o v} h => hw2 (o, v) h
    let E2 := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match E2 SF st2.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    ok_split wB_ok with hspB hpopB haxB hwwB hrB
    refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 hwwB).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hpops : ∀ p ∈ pushes, p.2 + 8 ≤ 216 ∧ word st2.data.dmem (R 208 m + BitVec.ofNat 64 p.2) = reg m p.1 :=
      fun p hp => by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hw2' (by simp [ws])⟩
    have hkeep : ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg st2.data q = reg m q :=
      fun q hq hn => by
        have := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes]) hn
    exact ⟨exit_ret (r := 0) rfl hBm2 (o := 208) (by decide) (hw2' (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspB (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => ⟨(hm3.regs .rax _ haxB).trans rfl, st1.data, st2.data, hdi1, hsi1, fr1, hk1m, hP, hq', hf3⟩,
      fun h => absurd h (by omega), exit_saved hm3 rfl hBm2 hpopB hpops hkeep,
      hm3.df.trans (hdf.trans (hm1.df.trans ha.cf.df))⟩

end

end X86.Pilot.ApplyHint.Frame
