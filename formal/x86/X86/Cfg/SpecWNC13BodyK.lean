module

public import X86.Cfg.SpecWNC13Iface

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the task head, a tree's head (`memset`)

The pilot's `s58`, `tStep`, `mStep`, `s109` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13BodyK

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

section
variable [XHostV]

/-- **The task head**: each tree's chunk in the slices, tree 0's head. -/
theorem s58W {k : Nat} (hp : Placed code k) : S58W k := by
  intro m hpre b task st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.base.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfK hP hk
  have c144 := h.c2.c144
  have hm : Match (EK m st) SK st.data := by
    have h0 : Match (EK m st) (init [2368, 32, 32, 32] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨h.base.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial
        trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 0)) (n := 32) rfl, ldG rfl hmG (by decide), c144]
      simp only [ofInt_natLit, add_ofNat_zero]
      rw [show 32 * 0 = 0 from rfl, add_ofNat_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) ((Sym.load 0 144 8).eval (EK m st)) = _
      rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 1)) (n := 32) rfl, ldG rfl hmG (by decide), c144,
        binAdd, ofInt_natLit, add_ofNat_zero, BitVec.add_comm]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        ((Sym.load 0 144 8).eval (EK m st))) = _
      rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 2)) (n := 32) rfl, ldG rfl hmG (by decide), c144,
        binAdd, binAdd, ofInt_natLit, add_ofNat_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine walk_thenW hp wK hwf (by walk_ret)
    (allWithin_box wK wK_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (kLeaf hpre h k0 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k1 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k2 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k3 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k4 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k5 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k6 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k7 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)

/-! ## A tree's head -/

/-- **A tree's head through `memset`**: its `acc` zero. -/
theorem tStepW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : PreX m) {b task t : Nat} {S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps cuts 109 ((init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]).withAlign 0 5) =
      some [⟨cs, S, .call "memset" 122⟩]) (hok : tOk S t = true) (st : MachineState) (h : At109 k m b task t st) :
    Eventually (wstep (Wt m)) (At122 k m b task t) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 122)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E ((init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]).withAlign 0 5) st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨h.tc.rsp.trans (eval_ptr rfl 32).symm, h.r12, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  refine walk_casesW hp hw hwf (fun lf hlf => by simp only [List.mem_singleton] at hlf; subst hlf; rfl)
    (fun lf hlf => by
      simp only [List.mem_singleton] at hlf
      subst hlf
      exact written_box (tOk_ww hok) (r := 0) rfl (by decide) (covG hpre.toPre))
    h.pc hm
    fun lf hlf st1 hh => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  unfold tOk at hok
  ok_split hok with kp dx si di sp r14 r15 w64 w176 ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rdi _ di).trans (eval_ptr rfl 1312)
  have hlen : Memset.len st1.data = 1024 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ si]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  have hz : (Memset.zone st1.data).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, g_add hP (by decide), BitVec.toNat_ofNat]
    omega
  have e1312 := g_add hP (o := 1312) (by decide)
  have hd := mapG hP hk1 (o := 1312) (n := 1024) (by decide)
  have hpm : Memset.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := part_ok hP.kMap hP.kNw hk1 (b := Memset.zone st1.data) (n := 48) (by omega) (by omega)
    refine ⟨?_, ?_, hzm, hzn, ?_, ?_, hm1.df.trans (h.tc.cf.df.trans hP.df)⟩
    · rw [hdst, hlen]; exact hd.1
    · rw [hdst, hlen]; exact hd.2
    · rw [hdst, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsp1, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      ((G m).toNat + 1312 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2336) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.stepW hcf1 hpc1 hms hpm (fun p h => by
      rcases hXn p h with h | h
      · exact gW hpre.toPre (lo := 0) (hi := 2368) (by omega) (by omega) (by decide) (by decide)
      · exact gW hpre.toPre (lo := 16) (hi := 24) (by omega) (by omega) (by decide) (by decide))
          (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
  rw [hdst, hlen, hbyte] at hbytes
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 1312) → 24 ≤ o → fwd m st2.data.dmem o = fwd m st1.data.dmem o :=
    fun o ho h1 h2 => fwd_keep hP hf2 ho fun p hp => by have := hXn p hp; omega
  have hld : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hsl := h.tc.sl t h.t3
  have ht := h.t3
  refine ⟨hpc2, tc_keep2 hpre h.tc (hf1.trans hf2) (fun p hp => ?_) (rsp_back hsp1 hsp2)
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp)) hcf2, h.t3, ?_, ?_,
    fun c hc e he c' hc' q hq => ?_, (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx), ?_, ?_⟩
  · rcases hp with hp | hp
    · obtain ⟨q, hq, hq1, hq2⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      unfold Prot2
      rcases hq with rfl | rfl | rfl <;> simp only at hq1 hq2 <;> omega
    · have := hXn p hp
      unfold Prot2
      omega
  · rw [hfw 64 (by decide) (by decide) (by decide), hw1 64 (by decide), w64]
    rfl
  · rw [hfw 176 (by decide) (by decide) (by decide), hw1 176 (by decide), w176]
    exact h.r15
  · show word st2.data.dmem (G m + BitVec.ofNat 64 (1312 + (256 * c + GkrMsgModel.accOff e c' q))) = 0
    have ho : 256 * c + GkrMsgModel.accOff e c' q + 8 ≤ 1024 := by unfold GkrMsgModel.accOff; omega
    rw [← offG]
    exact word_zero_of hbytes (hd.1.of_kept hsv2.2.1) ho
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14, hld _ (by omega)]
    exact hsl.2
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ r15, hld _ (by omega)]
    exact hsl.1

/-- **Back from `memset`**: the first group's head, or without groups the reduction. -/
theorem mStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b task t : Nat} (st : MachineState)
    (h : At122 k m b task t st) :
    Eventually (wstep (Wt m)) (fun st' => At133 k m b task t 0 st' ∨ At300 k m b task t st') st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  ok_split wM_ok' with a0kp a0sp a0ww a0rg a1kp a1dx a1sp a113 a188 a172 a1ww a1rg
  have hy : BinOp.apply .and .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709550592) = BitVec.ofNat 64 (1024 * nGr m t task) := by
    rw [h.r14, shl4, binAnd, show BitVec.ofNat 64 18446744073709550592 = BitVec.ofNat 64 (2 ^ 64 - 1024) from rfl,
      mask_eq]
  have hce : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 18446744073709550592))
      (.lit 0)).eval (EF m st) = decide (nGr m t task = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550592)) (BitVec.ofNat 64 0) = _
    have := nGr_lt m t task
    rw [hy, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    exact decide_eq_decide.mpr (by omega)
  have hlim : ∀ (lim : List (Nat × Nat × Nat)), lim.all (fun q => decide (72 ≤ q.2.1) && decide (q.2.2 ≤ 96)) = true →
      ∀ p, LimX (G m).toNat lim p → (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p :=
    fun lim hl p hp => by
      have := inLim hl hp
      unfold Prot
      omega
  have hacc := h.acc
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box wM wM_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc (matchF hP h.tc.rsp)
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have hn : nGr m t task = 0 := by
      have h1 := hc.1
      simp only [hce] at h1
      exact of_decide_eq_true h1
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf a0ww (by decide) h.tc.cf
    have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 72 ∨ 80 ≤ o) → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
      fun o ho h1 => fwd_keep hP hf1 ho fun p hp => outLim (o := o) (n := 8) (by simp; omega) hp
    have tc1 := tc_keep hpre h.tc hf1 (hlim _ (by decide)) ((hm1.regs .rsp _ a0sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 a0kp .rbp (by simp)).trans h.tc.rbp) hcf1
    rw [← hn] at tc1
    refine .done _ (.inr ⟨hpc1, tc1, h.t3, (hfw 64 (by decide) (by decide)).trans h.w64,
      (hfw 176 (by decide) (by decide)).trans h.w176, fun c hc e he c' hc' q hq => ?_⟩)
    rw [hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega), hacc c hc e he c' hc' q hq, hn]
    rfl
  · have hn : nGr m t task ≠ 0 := by
      have h1 := hc.1
      simp only [hce] at h1
      exact of_decide_eq_false h1
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf a1ww (by decide) h.tc.cf
    have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 72 ∨ 96 ≤ o) → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
      fun o ho h1 => fwd_keep hP hf1 ho fun p hp => by
        have := inLim (lo := 72) (hi := 96) (by decide) hp
        omega
    have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wM.S1.mem 0 o 8).eval (EF m st) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [a1rg]; rfl) rfl ho
    have hld : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval (EF m st) = fwd m st.data.dmem o :=
      fun o ho => ldG rfl hmG ho
    have htr : (Sym.bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8)
        (.bin .mul .W64 (.load 0 64 8) (.lit 2))) (.lit 4))).eval (EF m st) =
        treesP m + BitVec.ofNat 64 (48 * t) := by
      show BinOp.apply .add .W64 ((Sym.load 0 168 8).eval (EF m st)) (BinOp.apply .shl .W64
        (BinOp.apply .add .W64 ((Sym.load 0 64 8).eval (EF m st)) (BinOp.apply .mul .W64
          ((Sym.load 0 64 8).eval (EF m st)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
      rw [hld 168 (by decide), hld 64 (by decide), h.tc.c2.c168, h.w64, mulN, addN, shl4N, binAdd]
      congr 2
      omega
    have tc1 := tc_keep hpre h.tc hf1 (hlim _ (by decide)) ((hm1.regs .rsp _ a1sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 a1kp .rbp (by simp)).trans h.tc.rbp) hcf1
    refine .done _ (.inl ⟨hpc1, tc1, ⟨h.t3, by omega, (hfw 64 (by decide) (by decide)).trans h.w64, ?_, ?_,
      (hfw 176 (by decide) (by decide)).trans h.w176⟩, fun c hc e he c' hc' q hq => ?_,
      (keep_reg hm1 a1kp .rbx (by simp)).trans h.rbx, (hm1.regs .rdx _ a1dx).trans rfl,
      (hm1.regs .r13 _ a113).trans htr, (keep_reg hm1 a1kp .r15 (by simp)).trans ?_⟩)
    · rw [hw1 72 (by decide), a172]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .and .W64 (BinOp.apply .shl .W64
        (st.data.regs.get64 .r14) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550592)) = _
      rw [hy, h.r15, binAdd]
      rfl
    · rw [hw1 88 (by decide), a188]
      exact htr
    · rw [hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega), hacc c hc e he c' hc' q hq]
      rfl
    · show st.data.regs.get64 .r15 = _
      rw [h.r15]
      unfold grA
      rw [show 1024 * 0 = 0 from rfl, add_ofNat_zero]

/-- **A tree's head**: through `memset` to its first group's head, or without groups to the reduction. -/
theorem s109W {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) :
    S109W k := by
  intro m hpre b task t st h
  have ht := h.t3
  refine Eventually.bindW (?_ : Eventually (wstep (Wt m)) (At122 k m b task t) st) fun st1 h1 => mStepW hp hpre st1 h1
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · exact tStepW hp hms hpre wT0 t0 st h
  · exact tStepW hp hms hpre wT1 t1 st h
  · exact tStepW hp hms hpre wT2 t2 st h

end

end

end X86.Pilot.NC13BodyK
