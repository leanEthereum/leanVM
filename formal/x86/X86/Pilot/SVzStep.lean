module

public import X86.Pilot.SampleVecSpec

/-!
# `ProverState::sample_vec` with `self`'s first word zero after a sample

`SampleVec.Post` gives the state as `fsOf` reads it, whose held challenge is the low bit of `self`'s first byte.
`add_scalar` asks for the whole word zero, which every `sample` leaves (`Sample.Post`) and the slot walk keeps:
`callStepZ` (the call, `AfterZ`) and `slotStepZ` (the slot, `HeadZ` or `RetZ`), copies of `SampleVec.callStep` and
`SampleVec.slotStep` carrying that word.
-/

namespace X86.Pilot.SVz

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec_3beaba58 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel X86.Pilot.SampleVec
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The postcondition with `self`'s first word zero** once a sample was drawn. -/
def PostZ (m m' : MachineData) : Prop := Post m m' ∧ (nOf m ≠ 0 → word m'.dmem (sfOf m) = 0)

def RetZ (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostZ m st.data

/-- The loop's head, the word zero after the first sample. -/
def HeadZ (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  Head k m q i st ∧ (0 < i → word st.data.dmem (sfOf m) = 0)

/-- Back from `sample`, the word zero. -/
def AfterZ (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  After k m q i st ∧ word st.data.dmem (sfOf m) = 0

/-- **The call**: from the head, `sample`, which zeroes the word. -/
theorem callStepZ {k : Nat} (hp : Placed code k) (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} (st : MachineState) (hH : Head k m q i st) :
    Eventually (stepX) (AfterZ k m q i) st := by
  have hI := hH.inv
  obtain ⟨hRm, hRn, -⟩ := hpre.stk.frame
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have tSp := hpre.tSp
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have r0 := hRn
  unfold NoWrap at t0 s0 r0
  have hRm1 : Mapped st.data.dmem (R 80 m) 88 := hRm.of_kept hI.cf.kept
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 46)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm1, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hcs hdi hsp hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hI.cf.kept.trans hk1
  have hreg1 : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r := fun r hr => hm1.calleeSaved hcs r hr
  have hs1 : Sample.selfOf st1.data = sfOf m := (hm1.regs .rdi _ hdi).trans hI.r15
  have hF1 : Sample.F st1.data = T m := f_eq hsp1
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := by
    have rcW := hpre.rcW
    have rcT := hpre.rcT
    have rcS := hpre.rcS
    have rcG := hpre.rcG
    have rc0 := hpre.rcNw
    have b0 := base_nw (self := ‹AllocModel›)
    have w0 := hpre.stk.wNw
    unfold NoWrap at rc0 b0 w0
    unfold Apart at rcW rcT rcS rcG
    refine hpre.rcAt.of_sameOutside (hI.frame.trans hf1) fun j hj hx => ?_
    rw [rcBytes_length] at hj
    rcases hx with (hx | hx | hx | hx | hx) | hx
    · exact RustAlloc.not_fresh hI.fresh (by rw [hpre.rcAt j (by rw [rcBytes_length]; exact hj)]; rfl) hx
    all_goals revert hx; range_omega
  have hP : Sample.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrc, hpre.rcNw, ?_, ?_⟩
    · rw [hs1]; exact hpre.sMap.of_kept hkm1
    · rw [hs1]; exact hpre.sNw
    · rw [hsp1, hR]; omega
    · rw [hF1]; exact (hpre.tMap.mono (by omega)).of_kept hkm1
    · rw [hF1]; exact hpre.tNw.mono (by omega)
    · rw [hs1, hF1]; exact hpre.sT.mono (Nat.le_refl _) (by omega)
    · rw [hs1]; exact hpre.rcS
    · rw [hF1]; exact hpre.rcT.mono (Nat.le_refl _) (by omega)
  refine CallFrame.step (hI.cf.walk hm1 hwf hww (r := 0) (sz := 88) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne) hpc1 hsmp hP
    (X := fun a => InRange (sfOf m) 232 a ∨ InRange (T m) 304 a)
    (fun d' hq => ⟨by have h := smp_frame hq; rw [hs1, hF1] at h; exact h, hq.2.2.2⟩)
    (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have sT := hpre.sT
    unfold Apart at sT
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (h | h) <;> revert h <;> range_omega
  have hz : word st2.data.dmem (sfOf m) = 0 := by
    have := hq.1
    rwa [hs1] at this
  have hsm := sample_spec hP hq
  rw [hs1] at hsm
  have hfs1 : fsOf st1.data.dmem (sfOf m) = fsOf st.data.dmem (sfOf m) := by
    have sT := hpre.sT
    unfold Apart at sT
    exact fsOf_congr fun j hj => hf1 _ (by range_omega)
  rw [hfs1, hH.fs] at hsm
  obtain ⟨hfs2, hrr⟩ := hsm
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun a => InRange (sfOf m) 232 a ∨ InRange (T m) 312 a) := by
    have h := smp_frame hq
    rw [hs1, hF1] at h
    exact (hf1.trans h).mono fun a h => by
      rcases h with h | h | h
      · exact .inr (by revert h; range_omega)
      · exact .inl h
      · exact .inr (h.mono (by decide))
  refine ⟨⟨hI.keep hpre (fun r hr => (hcs2 r hr).trans (hreg1 r hr)) (hsp2.trans (by rw [hsp1, hI.rsp]))
    (hq.2.2.2.2.2.trans (hm1.df)) (hk1.trans hq.2.2.2.2.1) hf2, hpc2, hfs2, ?_, ?_⟩, hz⟩
  · exact (Prod.mk.inj hrr).1
  · exact (Prod.mk.inj hrr).2

/-- The slot walk keeps `self`'s first word. -/
theorem slot_word {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {d d' : MachineData}
    (hI : Inv m q i d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ j < 8, X (sfOf m + BitVec.ofNat 64 j) →
      InRange (R 80 m + BitVec.ofNat 64 32) 8 (sfOf m + BitVec.ofNat 64 j) ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 (sfOf m + BitVec.ofNat 64 j) ∨
      InRange (outOf m) 24 (sfOf m + BitVec.ofNat 64 j)) :
    word d'.dmem (sfOf m) = word d.dmem (sfOf m) := by
  obtain ⟨-, mS, -⟩ := exit_misses hpre hI
  exact hf.word fun j hj hx => mS j (by omega) (hX j hj hx)

/-- **The slot**: the challenge into slot `i`; the head with `i + 1`, or `out` and the return; the word kept. -/
theorem slotStepZ {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat}
    (st : MachineState) (hA : AfterZ k m q i st) :
    Eventually (stepX) (fun st' => RetZ m st' ∨ HeadZ k m q (i + 1) st') st := by
  have hI := hA.1.inv
  have hwf := envC_wf hpre hI
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval
      (EC m q i st.data) = b → (b = true ↔ i + 1 ≠ nOf m) := by
    intro b hb
    have hlt := hI.lt
    have e : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval
        (EC m q i st.data) = !(BitVec.ofNat 64 (nOf m - i) - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show (EC m q i st.data).regs .r13 = reg st.data .r13 from rfl, hI.r13]
    have h64 : nOf m < 2 ^ 64 := (reg m .rdx).isLt
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨hsm, hsn, hpe, aRp, aop, aqS⟩ := hI.slot hpre
  ok_split wC_ok with hsp0 h120 h130 hkp0 hw0 hw8 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hs0 hs8 hww1 hr1
  refine walk_then hp wC hwf (by walk_ret) hA.1.pc (envC_match hI) ⟨fun st' ⟨hm', hc, hpc'⟩ =>
    .done _ (.inr ⟨back hpre hA.1 hwf hm' ((hc0 _ hc.1).mp rfl) hpc', fun _ => ?_⟩),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hf : SameOutside st.data.dmem st'.data.dmem (InRange (q + BitVec.ofNat 64 (16 * i)) 16) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    exact (slot_word hpre hI hf fun j _ hx => .inr (.inl hx)).trans hA.2
  · have hlast : i + 1 = nOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨h1, h2, h3⟩ := exit hpre hA.1 hwf hm' hlast hpc'
    exact ⟨h1, h2, h3, fun _ => (slot_word hpre hI (exit_frame hpre hI hwf hm') fun j _ hx => hx).trans hA.2⟩

end

end

end X86.Pilot.SVz
