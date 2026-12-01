module

public import X86.Pilot.ColKappa

/-!
# `cpu::layout::col_kappa_sources`: the steps and the contract

`toC` runs to `malloc`, then the first loop and the stores (`wB`), to the tables' loop; `toD` the tables' loop (`wC`);
`toRet` the last loop and `out` (`wD`). The block's words after each are `val` of `f1`, `g2`, `fin` (`blockWord`).
-/

namespace X86.Pilot.ColKappa

open X86.Sym X86.Code.F.Layout_col_kappa_sources_b1db2fba X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem kept4_cs : ∀ r ∈ kept4, calleeSaved r = true := by
  intro r hr
  simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem tab_mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hn : bs.length = n) : Mapped d a n :=
  hn ▸ Mapped.of_bytesAt h

/-- The block's entries from its words after the three loops. -/
theorem entries {d : DataMem} {q lb : BitVec 64}
    (fw : ∀ w < 474, word d (q + BitVec.ofNat 64 (8 * w)) = val lb (fin (8 * w))) :
    ∀ j < nColumns, entOk d q lb j := by
  intro j hj
  have h : entB colKappaSources[j]? j = true := List.all_eq_true.mp fin_ok j (List.mem_range.mpr hj)
  have hj' : j < 158 := hj
  unfold entOk
  rcases hcs : colKappaSources[j]? with _ | _ | ⟨s, a⟩
  · rw [hcs] at h
    simp only [entB, beq_iff_eq] at h
    dsimp only
    rw [show 24 * j = 8 * (3 * j) by omega] at h ⊢
    rw [fw _ (by omega), h]
    rfl
  · rw [hcs] at h
    simp only [entB, beq_iff_eq] at h
    dsimp only
    rw [show 24 * j = 8 * (3 * j) by omega] at h ⊢
    rw [fw _ (by omega), h]
    rfl
  · rw [hcs] at h
    simp only [entB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h8⟩, h16⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [show 24 * j = 8 * (3 * j) by omega] at h0 ⊢
      rw [fw _ (by omega), h0]
      rfl
    · rw [show 24 * j + 8 = 8 * (3 * j + 1) by omega] at h8 ⊢
      rw [fw _ (by omega), h8]
      rfl
    · rw [show 24 * j + 16 = 8 * (3 * j + 2) by omega] at h16 ⊢
      rw [fw _ (by omega), h16, val_adjS]

section
variable [AllocModel] [XHostV]

/-- **To the tables' loop**: `malloc(3792)`, the first loop and the stores. -/
theorem toC {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ q, Pt k m q 31 st ∧
      ∀ w < 474, word st.data.dmem (q + BitVec.ofNat 64 (8 * w)) = val (lbOf m) (f1 (8 * w)))
      ⟨m, Host.addrOf k⟩ := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hRG := hs.frameG
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  let EA := Env.ofMachine m [(R 32 m, 40)] (fun _ => 0) (Host.addrOf (k + 8)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (r_add 32 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 h140 hk0 hw16 hw24 hw32 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 32 m) 32) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 32 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (R 32 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [hr0]; rfl) rfl ho
  have hcf1 : CallFrame m (R 32 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hW1 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW1 24 (by decide)).trans (by rw [hw24]; rfl)
    · refine (hW1 32 (by decide)).trans ?_
      rw [hw32]
      show EA.load 0 32 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  refine call_leaf hpc1 hmal (mallocPre hs hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 3792 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 32 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 32 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx0)
  have h142 : reg st2.data .r14 = lbOf m := (hsv.1 .r14 rfl).trans (hm1.regs .r14 _ h140)
  obtain ⟨t8, t9, t2, t3⟩ := tabs hpre hF hfr
  have aRo := apartR hs hpre.oNw (by decide) hpre.oW
  have aRb := apartR hs hpre.bNw (by decide) hpre.bW
  have aRw := apartR hs hpre.wNw (by decide) hpre.wW
  have aRp := apartR hs hpre.pNw (by decide) hpre.pW
  have aRq := apartR hs hpre.qNw (by decide) hpre.qW
  have aRk : Apart (R 32 m) 40 (reg st2.data .rax) 3792 :=
    (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have aok : Apart (outOf m) 24 (reg st2.data .rax) 3792 :=
    (AllocZeroed.fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw).symm
  have aob := hpre.bO.symm
  have aow := hpre.wO.symm
  have aop := hpre.pO.symm
  have aoq := hpre.qO.symm
  have akb := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.bAt rfl) (by decide) hpre.bNw
  have akw := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.wAt rfl) (by decide) hpre.wNw
  have akp := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.pAt rfl) (by decide) hpre.pNw
  have akq := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.qAt rfl) (by decide) hpre.qNw
  have bw := hpre.bw
  have bp := hpre.bp
  have bq := hpre.bq
  have wp := hpre.wp
  have wq := hpre.wq
  have pq := hpre.pq
  have hRm2 : Mapped st2.data.dmem (R 32 m) 40 := hRm.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 32 m, 40), (outOf m, 24), (reg st2.data .rax, 3792), (tb t8L, 48),
    (tb t9L, 48), (tb c2L, 4), (tb c3L, 4)] (fun _ => 0) 0
  have hwfB : EB.WF := by
    show (Env.ofMachine st2.data [(R 32 m, 40), (outOf m, 24), (reg st2.data .rax, 3792), (tb t8L, 48),
      (tb t9L, 48), (tb c2L, 4), (tb c3L, 4)] (fun _ => 0) 0).WF
    refine Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩, ⟨hF.2.2.1, hF.1⟩,
      ⟨tab_mapped t8 rfl, hpre.bNw⟩, ⟨tab_mapped t9 rfl, hpre.wNw⟩, ⟨tab_mapped t2 rfl, hpre.pNw⟩,
      ⟨tab_mapped t3 rfl, hpre.qNw⟩, trivial⟩ ?_
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    repeat' apply And.intro
    all_goals first | trivial | assumption
  have hmB0 : Match EB SB0 st2.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, (ptr0 rfl).symm, trivial⟩
    ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
  have hmB : Match EB SB st2.data :=
    (((hmB0.withKnownTable (r := 3) (by rw [Env.base_eq (b := tb t8L) (n := 48) rfl]; exact t8)
      known_ok3).withKnownTable (r := 4) (by rw [Env.base_eq (b := tb t9L) (n := 48) rfl]; exact t9)
      known_ok4).withKnownTable (r := 5)
      (by rw [Env.base_eq (b := tb c2L) (n := 4) rfl]; exact t2) known_ok5).withKnownTable (r := 6)
      (by rw [Env.base_eq (b := tb c3L) (n := 4) rfl]; exact t3) known_ok6
  have hp3 : (Sym.ptr 2 0).eval EB = reg st2.data .rax := ptr0 rfl
  ok_split wB_ok with hspB hraxB hrcxB hrbxB hr14B hk4B hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_, fun w hw => ?_⟩, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.ptr 2 0).eval EB) ((Sym.ptr 2 0).eval EB))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hp3] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  · have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (reg st2.data .rax) 3792) := by
      have h := hm3.sameOutside_range hwfB hwwB (r := 2) (sz := 3792) (lo := 0) (hi := 3792) rfl hF.1 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hlv : ∀ a, live st3.data.dmem a = live st2.data.dmem a := live_eq hfB fun j hj h =>
      not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hj h
    refine ⟨hpc3, (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8), (hm3.regs .rax _ hraxB).trans hp3,
      hm3.regs .rcx _ hrcxB, (hm3.regs .rbx _ hrbxB).trans (ptr0 rfl), (hm3.regs .r14 _ hr14B).trans h142,
      fun r hr => (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4B r hr))).trans
        ((hsv.1 r (kept4_cs r hr)).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr)))),
      hcf2.walk hm3 hwfB hwwB (r := 0) (sz := 40) rfl rfl fun a ha hne b sz' hb => ?_, hp0, h16,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfB), hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hadd.1, fun a ha => (hlv a).trans (hadd.2 a ha), hadd.3⟩,
      (hfr.trans hfB).mono fun a h => h.elim id .inl⟩
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.1]
    exact aRk.symm
  · have hlr : isLR (f1 (8 * w)) = true := List.all_eq_true.mp f1_lr w (List.mem_range.mpr hw)
    have hne : f1 (8 * w) ≠ .load 2 (8 * w) 8 := fun h => by
      rw [h] at hlr
      simp [isLR] at hlr
    rw [blockWord hm3 hwfB rfl (by rw [hrB]; rfl) hF.2.2.1 h142 hw
      (beq_iff_eq.mp (List.all_eq_true.mp wB_mem w (List.mem_range.mpr hw))) (.inr hlr)]
    split
    · exact absurd ‹_› hne
    · rfl

/-- **To the last loop**: the tables' loop. -/
theorem toD {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} (st : MachineState)
    (hP : Pt k m q 31 st)
    (hw1 : ∀ w < 474, word st.data.dmem (q + BitVec.ofNat 64 (8 * w)) = val (lbOf m) (f1 (8 * w))) :
    Eventually (stepX) (fun st' => Pt k m q 57 st' ∧ reg st'.data .rdx = 0 ∧
      ∀ w < 474, word st'.data.dmem (q + BitVec.ofNat 64 (8 * w)) = val (lbOf m) (g2 (8 * w))) st := by
  have hs := hpre.stk
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hF := hP.fresh
  have hk := hP.cf.kept
  obtain ⟨t8, t9, -, -⟩ := tabs hpre hF hP.frame
  have aRo := apartR hs hpre.oNw (by decide) hpre.oW
  have aRb := apartR hs hpre.bNw (by decide) hpre.bW
  have aRw := apartR hs hpre.wNw (by decide) hpre.wW
  have aRk : Apart (R 32 m) 40 q 3792 := (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have aok : Apart (outOf m) 24 q 3792 := (AllocZeroed.fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw).symm
  have aob := hpre.bO.symm
  have aow := hpre.wO.symm
  have akb := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.bAt rfl) (by decide) hpre.bNw
  have akw := AllocZeroed.fresh_apart hF (by decide) (tab_mapped hpre.wAt rfl) (by decide) hpre.wNw
  have bw := hpre.bw
  let EC := Env.ofMachine st.data [(R 32 m, 40), (outOf m, 24), (q, 3792), (tb t8L, 48), (tb t9L, 48)]
    (fun _ => 0) 0
  have hwfC : EC.WF := by
    show (Env.ofMachine st.data [(R 32 m, 40), (outOf m, 24), (q, 3792), (tb t8L, 48), (tb t9L, 48)]
      (fun _ => 0) 0).WF
    refine Env.wf_of ⟨⟨hRm.of_kept hk, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hF.2.2.1, hF.1⟩,
      ⟨tab_mapped t8 rfl, hpre.bNw⟩, ⟨tab_mapped t9 rfl, hpre.wNw⟩, trivial⟩ ?_
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    repeat' apply And.intro
    all_goals first | trivial | assumption
  have hmC0 : Match EC SC0 st.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rax.trans (ptr0 rfl).symm, hP.rcx, hP.rbx.trans (ptr0 rfl).symm, trivial⟩
    ⟨rfl, rfl, trivial⟩ trivial trivial
  have hmC : Match EC SC st.data :=
    (hmC0.withKnownTable (r := 3) (by rw [Env.base_eq (b := tb t8L) (n := 48) rfl]; exact t8)
      known_ok3).withKnownTable (r := 4) (by rw [Env.base_eq (b := tb t9L) (n := 48) rfl]; exact t9) known_ok4
  ok_split wC_ok with hspC hraxC hrcxC hrdxC hrbxC hr14C hk4C hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hP.pc hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hfC : SameOutside st.data.dmem st3.data.dmem (InRange q 3792) := by
    have h := hm3.sameOutside_range hwfC hwwC (r := 2) (sz := 3792) (lo := 0) (hi := 3792) rfl hF.1 (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hlv : ∀ a, live st3.data.dmem a = live st.data.dmem a := live_eq hfC fun j hj h =>
    not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hj h
  refine ⟨⟨hpc3, (hm3.regs .rsp _ hspC).trans (eval_ptr rfl 8), (hm3.regs .rax _ hraxC).trans (ptr0 rfl),
    hm3.regs .rcx _ hrcxC, (hm3.regs .rbx _ hrbxC).trans (ptr0 rfl), (hm3.regs .r14 _ hr14C).trans hP.r14,
    fun r hr => (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4C r hr))).trans (hP.cs r hr),
    hP.cf.walk hm3 hwfC hwwC (r := 0) (sz := 40) rfl rfl fun a ha hne b sz' hb => ?_, hP.q0, hP.al,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hP.adds.1, fun a ha => (hlv a).trans (hP.adds.2 a ha), hP.adds.3⟩,
    (hP.frame.trans hfC).mono fun a h => h.elim id .inl⟩, hm3.regs .rdx _ hrdxC, fun w hw => ?_⟩
  · simp only [List.mem_singleton] at ha
    subst ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.1]
    exact aRk.symm
  · have hor : f2 (8 * w) = .load 2 (8 * w) 8 ∨ isLR (f2 (8 * w)) = true := by
      have h := List.all_eq_true.mp f2_lr w (List.mem_range.mpr hw)
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact h
    rw [blockWord hm3 hwfC rfl (by rw [hrC]; rfl) hF.2.2.1 hP.r14 hw
      (beq_iff_eq.mp (List.all_eq_true.mp wC_mem w (List.mem_range.mpr hw))) hor]
    unfold g2
    split
    · exact hw1 w hw
    · rfl

/-- **The return**: the last loop and `out`. -/
theorem toRet {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} (st : MachineState)
    (hP : Pt k m q 57 st) (hdx : reg st.data .rdx = 0)
    (hw2 : ∀ w < 474, word st.data.dmem (q + BitVec.ofNat 64 (8 * w)) = val (lbOf m) (g2 (8 * w))) :
    Eventually (stepX) (Ret m) st := by
  have hs := hpre.stk
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hF := hP.fresh
  have hk := hP.cf.kept
  have aRo := apartR hs hpre.oNw (by decide) hpre.oW
  have aRk : Apart (R 32 m) 40 q 3792 := (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have aok : Apart (outOf m) 24 q 3792 := (AllocZeroed.fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw).symm
  have hRm1 : Mapped st.data.dmem (R 32 m) 40 := hRm.of_kept hk
  let ED := Env.ofMachine st.data [(R 32 m, 40), (outOf m, 24), (q, 3792)] (fun _ => 0) 0
  have hwfD : ED.WF := by
    show (Env.ofMachine st.data [(R 32 m, 40), (outOf m, 24), (q, 3792)] (fun _ => 0) 0).WF
    refine Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hF.2.2.1, hF.1⟩, trivial⟩ ?_
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    repeat' apply And.intro
    all_goals first | trivial | assumption
  have hmD : Match ED SD st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rax.trans (ptr0 rfl).symm, hP.rcx, hdx, hP.rbx.trans (ptr0 rfl).symm,
      trivial⟩ trivial trivial trivial
  ok_split wD_ok with hspD hpopD hl0 hl8 hl16 hwwD hrD
  refine walk_then hp wD hwfD (by walk_ret) hP.pc hmD ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hfD : SameOutside st.data.dmem st3.data.dmem (fun a => InRange (outOf m) 24 a ∨ InRange q 3792 a) :=
    (hm3.sameOutside_within hwfD hwwD).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)
  have hk3 := hm3.kept hwfD
  have hlv : ∀ a, live st3.data.dmem a = live st.data.dmem a := live_eq hfD fun j hj h =>
    h.elim (fun h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hj h)
      fun h => not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hj h
  have hWo : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wD.S0.mem 1 o 8).eval ED := fun o ho => hm3.word hwfD (r := 1) (sz := 24) (by rw [hrD]; rfl) rfl ho
  have hb8 : blk m st3.data = q := by unfold blk; rw [hWo 8 (by decide), hl8]; exact ptr0 rfl
  have fw : ∀ w < 474, word st3.data.dmem (q + BitVec.ofNat 64 (8 * w)) = val (lbOf m) (fin (8 * w)) := by
    intro w hw
    have hor : f3 (8 * w) = .load 2 (8 * w) 8 ∨ isLR (f3 (8 * w)) = true := by
      have h := List.all_eq_true.mp f3_lr w (List.mem_range.mpr hw)
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact h
    rw [blockWord hm3 hwfD rfl (by rw [hrD]; rfl) hF.2.2.1 hP.r14 hw
      (beq_iff_eq.mp (List.all_eq_true.mp wD_mem w (List.mem_range.mpr hw))) hor]
    unfold fin
    split
    · rw [hw2 w hw]
      rfl
    · rfl
  refine ⟨exit_ret (r := 0) rfl hRm1 (o := 32) (by decide) (hP.cf.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspD (k := 40) (by rw [← r_add 32 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hb8]
  refine ⟨?_, by rw [hWo 16 (by decide), hl16]; rfl, hP.q0, hP.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hP.adds.1, fun a ha => (hlv a).trans (hP.adds.2 a ha), hP.adds.3⟩, fun j hj => ?_,
    (hP.frame.trans hfD).mono fun a ha => ?_,
    exit_saved hm3 rfl hRm1 hpopD (fun p hp => ?_) (fun r hr hr' => ?_), hk.trans hk3, hm3.df.trans hP.cf.df⟩
  · have h := hWo 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hl0]
    rfl
  · exact entries fw j hj
  · rcases ha with (ha | ha | ha) | (ha | ha)
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · exact .inl ha
    · exact .inr (.inl ha)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, hP.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hr'
    · exact hP.cs _ (by simp [kept4])
    · exact hP.cs _ (by simp [kept4])
    · exact hP.cs _ (by simp [kept4])
    · exact absurd (by simp) hr'
    · exact hP.cs _ (by simp [kept4])

/-- **The contract**: placed anywhere, `col_kappa_sources(log_bytecode)` returns the Rust's 158 entries. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) :
    Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  Eventually.bind (toC hp hmal hpre) fun st ⟨_, hP, hw1⟩ =>
    Eventually.bind (toD hp hpre st hP hw1) fun st' ⟨hP', hdx, hw2⟩ => toRet hp hpre st' hP' hdx hw2

end

end

end X86.Pilot.ColKappa
