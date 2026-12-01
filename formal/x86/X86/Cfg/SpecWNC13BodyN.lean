module

public import X86.Cfg.SpecWNC13BodyK

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the group's end, the reduction

The pilot's `s164`, `s250`, `s291`, `s300` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13BodyN

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13BodyInv
  X86.Pilot.NC13BodyKit
open X86.Pilot.GkrMsgModel (addA)

@[expose] public section

section
variable [XHostV]

/-- **The group's end**: the next group's head, or after the last the reduction. -/
theorem s164W {k : Nat} (hp : Placed code k) : S164W k := by
  intro m hpre b task t j st h
  have hP := hpre.toPre
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  ok_split wN_ok with kp dx sp r15 mem rg
  have hgw := h.gw
  -- The leaf's facts, common to both sides.
  have common : ∀ st1 : MachineState, Match (EF m st) wN.S0 st1.data →
      TC m b task t (j + 1) st1.data ∧ (∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o) ∧
      st1.data.regs.get64 .rbx = BitVec.ofNat 64 task ∧ st1.data.regs.get64 .rdx = BitVec.ofNat 64 (j + 1) ∧
      st1.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t) ∧
      st1.data.regs.get64 .r15 = grA m t task (j + 1) := fun st1 hm1 => by
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wN_w (by decide) h.tc.cf
    refine ⟨tc_keep hpre h.tc hf1 (fun p hp => absurd hp limX_nil) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp) hcf1,
      fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil, (keep_reg hm1 kp .rbx (by simp)).trans h.rbx,
      ?_, (keep_reg hm1 kp .r13 (by simp)).trans h.r13, ?_⟩
    · rw [hm1.regs .rdx _ dx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      rw [h.rdx, addN]
    · rw [hm1.regs .r15 _ r15]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .r15) = _
      rw [h.r15]
      exact grA_succ m t task j
  have hcond : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .r15)) (.load 0 72 8)).eval (EF m st) = true ↔
      j + 1 = nGr m t task) := by
    show decide (BitVec.ofNat 64 1024 + st.data.regs.get64 .r15 = (EF m st).load 0 72 8) = true ↔ _
    rw [load_eq rfl hmG (by decide), h.r15, grA_succ]
    simp only [decide_eq_true_eq]
    refine ⟨fun e => grA_inj (by have := hgw.jlt; omega) (Nat.le_refl _) (e.trans hgw.w72), fun e => ?_⟩
    rw [e]
    exact hgw.w72.symm
  refine walk_thenW hp wN hwf (by walk_ret)
    (allWithin_box wN wN_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc (matchF hP h.tc.rsp)
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · obtain ⟨tc1, hfw, hbx, hdx, h13, h15⟩ := common st1 hm1
    have hlt : j + 1 < nGr m t task := by
      have h1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .r15)) (.load 0 72 8)).eval (EF m st) =
          false := by
        simpa [CondsOk, AllOf, SBool.eval] using hc
      have h2 := hgw.jlt
      have h3 : ¬ j + 1 = nGr m t task := fun e => by rw [hcond.mpr e] at h1; cases h1
      omega
    exact .done _ (.inl ⟨hpc1, tc1, ⟨hgw.t3, hlt, (hfw 64 (by decide)).trans hgw.w64,
      (hfw 72 (by decide)).trans hgw.w72, (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega)).trans (h.acc c hc e he c' hc' q hq),
      hbx, hdx, h13, h15⟩)
  · obtain ⟨tc1, hfw, -, -, -, -⟩ := common st1 hm1
    have he : j + 1 = nGr m t task := by
      have h1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .r15)) (.load 0 72 8)).eval (EF m st) = true := by
        simpa [CondsOk, AllOf, SBool.eval] using hc
      exact hcond.mp h1
    rw [he] at tc1
    refine .done _ (.inr ⟨hpc1, tc1, hgw.t3, (hfw 64 (by decide)).trans hgw.w64,
      (hfw 176 (by decide)).trans hgw.w176, fun c hc e he' c' hc' q hq => ?_⟩)
    rw [hfw _ (by unfold GkrMsgModel.accOff; omega), ← he]
    exact h.acc c hc e he' c' hc' q hq

/-- **Back from `add_message`**: the group's end. -/
theorem s250W {k : Nat} (hp : Placed code k) : S250W k := by
  intro m hpre b task t j st h
  have hP := hpre.toPre
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  ok_split wA_ok with cs kp dx sp mem rg
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box wA wA_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc (matchF hP h.tc.rsp)
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wA_w (by decide) h.tc.cf
  have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
  have hgw := h.gw
  refine .done _ ⟨hpc1, tc_keep hpre h.tc hf1 (fun p hp => absurd hp limX_nil)
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32)) ((reg_cs hm1 cs (q := .rbp) rfl).trans h.tc.rbp) hcf1,
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
      (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega)).trans (h.acc c hc e he c' hc' q hq),
    (reg_cs hm1 cs (q := .rbx) rfl).trans h.rbx, ?_, (reg_cs hm1 cs (q := .r13) rfl).trans h.r13,
    (reg_cs hm1 cs (q := .r15) rfl).trans h.r15⟩
  rw [hm1.regs .rdx _ dx]
  exact (load_eq rfl hmG (by decide)).trans h.w40

/-- **Back from the `None` arm's `add_message`**: the next half group, or after the second the group's end. -/
theorem s291W {k : Nat} (hp : Placed code k) : S291W k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  have hk : Kept m.dmem st.data.dmem := h.ni.gi.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  have hni := h.ni
  have hgw := hni.gi.gw
  have hgi := hni.gi
  have hS : ∀ i' : Nat, i' < 2 → st.data.regs.get64 .r12 = BitVec.ofNat 64 i' → Match (EF m st)
      ((init [2368] [(.rsp, .ptr 0 32), (.r12, .lit i')]).withAlign 0 5) st.data := fun i' _ h12 => by
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
    have h0 : Match (EF m st) (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit i')]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨h.ni.gi.tc.rsp.trans (eval_ptr rfl 32).symm, h12, trivial⟩ trivial trivial
        trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  have hfwK : ∀ (st1 : MachineState) (S : SState), Match (EF m st) S st1.data → writesWithin S [] = true →
      CallFrame m (SA m) (svWs m) st1.data ∧ SameOutside st.data.dmem st1.data.dmem (LimX (G m).toNat []) ∧
      ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 S hm1 hw => by
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf hw (by decide) h.ni.gi.tc.cf
    exact ⟨hcf1, hf1, fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
  · ok_split wJ0_ok with kp ax sp r12 mem rg
    refine walk_thenW hp wJ0 hwf (by walk_ret)
      (allWithin_box wJ0 wJ0_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc
        (hS 0 (by decide) h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1, hfw⟩ := hfwK st1 _ hm1 wJ_w.1
    refine .done _ (.inl ⟨rfl, hpc1, ⟨⟨tc_keep hpre hgi.tc hf1 (fun p hp => absurd hp limX_nil)
      ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp .rbp (by simp)).trans hgi.tc.rbp) hcf1,
      ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
        (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
      (hfw 40 (by decide)).trans hgi.w40, (hfw 80 (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
      (hfw 56 (by decide)).trans hni.w56, (hfw 400 (by decide)).trans hni.w400, (hfw 408 (by decide)).trans hni.w408,
      (keep_reg hm1 kp .r13 (by simp)).trans hni.r13, (keep_reg hm1 kp .r15 (by simp)).trans hni.r15⟩, by decide,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega)).trans (h.acc c hc e he c' hc' q hq),
      (hm1.regs .rax _ ax).trans rfl, (hm1.regs .r12 _ r12).trans rfl⟩)
  · ok_split wJ1_ok with kp ax bx dx sp r12 mem rg
    refine walk_thenW hp wJ1 hwf (by walk_ret)
      (allWithin_box wJ1 wJ1_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc
        (hS 1 (by decide) h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1, hfw⟩ := hfwK st1 _ hm1 wJ_w.2
    have hg := grp_of hgi.tc hgw.t3 hgw.jlt
    have tc1 := tc_next hgi.tc fun q hq => hgi.tc.cur t j hg (.inr ⟨hni.np, hni.rs⟩) q hq
    refine .done _ (.inr ⟨rfl, hpc1, tc_keep hpre tc1 hf1 (fun p hp => absurd hp limX_nil)
      ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp .rbp (by simp)).trans hgi.tc.rbp) hcf1,
      ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
        (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
      fun c hc e he c' hc' q hq => ?_, ?_, ?_, (keep_reg hm1 kp .r13 (by simp)).trans hni.r13,
      (keep_reg hm1 kp .r15 (by simp)).trans hni.r15⟩)
    · rw [hfw _ (by unfold GkrMsgModel.accOff; omega), h.acc c hc e he c' hc' q hq, accH_two hni.np hni.rs hni.eq]
    · rw [hm1.regs .rbx _ bx]
      exact (load_eq rfl hmG (by decide)).trans hgi.tc.w48
    · rw [hm1.regs .rdx _ dx]
      exact (load_eq rfl hmG (by decide)).trans hgi.w40

end

end

end X86.Pilot.NC13BodyN

namespace X86.Pilot.NC13BodyZ

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.ReduceMap (red64 add_self_shl mul8_shl)
open X86.Pilot.GkrMsgModel (A8 accOff)

@[expose] public section

section
variable [XHostV]

/-- **The reduction**: tree `t`'s sums into its messages; the next tree, the next task, or the block's tail. -/
theorem s300W {k : Nat} (hp : Placed code k) : S300W k := by
  intro m hpre b task t st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfZ (k := k) hP hk
  have hm := matchZ (k := k) hP h
  have hO : ∀ c < 4, ∀ w < 2, (EZ k m st).load 0 (512 + 64 * t + 16 * c + 8 * w) 8 = msgTo m b task t c w := by
    intro c hc w hw
    rw [show (EZ k m st).load 0 (512 + 64 * t + 16 * c + 8 * w) 8 =
      (Sym.load 0 (512 + 64 * t + 16 * c + 8 * w) 8).eval (EZ k m st) from rfl,
      ldG rfl hmG (by have := h.t3; omega), h.tc.msg t h.t3 c hc w hw]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  have hA : ∀ c < 4, ∀ w < 2, ∀ e < 8, ∀ q < 2,
      (EZ k m st).load 0 (1312 + (256 * c + accOff e w q)) 8 = treeAcc m t task c e w q := by
    intro c hc w hw e he q hq
    rw [show (EZ k m st).load 0 (1312 + (256 * c + accOff e w q)) 8 =
      (Sym.load 0 (1312 + (256 * c + accOff e w q)) 8).eval (EZ k m st) from rfl,
      ldG rfl hmG (by unfold accOff; omega)]
    exact h.acc c hc e he w hw q hq
  have hnew : ∀ (S : SState) (st1 : MachineState), Match (EZ k m st) S st1.data → S.regions = [2368] →
      (S, t) ∈ [(wZ0.S0, 0), (wZ1.S0, 1), (wZ2.S0, 2), (wZ2.S1, 2)] →
      ∀ c < 4, ∀ w < 2, fwd m st1.data.dmem (512 + 64 * t + 16 * c + 8 * w) = msgTo m b (task + 1) t c w := by
    intro S st1 hm1 hrg hin c hc w hw
    unfold fwd
    rw [hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl (by have := h.t3; omega), zmsg hin c hc w hw,
      msgS_ev _ t c w _ _ (hA c hc w hw) (hO c hc w hw), msgTo_succ m h.tc.lo]
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by have := h.t3; omega
  · ok_split wZ0_ok with kp ax bx cx sp r12 r15 ww rg
    refine walk_thenW hp wZ0 hwf (by walk_ret)
      (allWithin_box wZ0 wZ0_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
    have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
      simp only [limX_cons] at hp
      rcases hp with hp | hp
      · exact .inl (by omega)
      · exact absurd hp limX_nil) (hnew _ st1 hm1 rg (.head _))
    exact .done _ (.inl ⟨by decide, hpc1, tc_of tm ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp) hcf1, by decide,
      (hm1.regs .rbx _ bx).trans ((ldG rfl hmG (by decide)).trans h.tc.w48), (hm1.regs .r12 _ r12).trans rfl,
      (hm1.regs .r15 _ r15).trans ((eval_ptr rfl 584).trans rfl)⟩)
  · ok_split wZ1_ok with kp ax bx cx sp r12 r15 ww rg
    refine walk_thenW hp wZ1 hwf (by walk_ret)
      (allWithin_box wZ1 wZ1_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
    have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
      simp only [limX_cons] at hp
      rcases hp with hp | hp
      · exact .inl (by omega)
      · exact absurd hp limX_nil) (hnew _ st1 hm1 rg (.tail _ (.head _)))
    exact .done _ (.inl ⟨by decide, hpc1, tc_of tm ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp) hcf1, by decide,
      (hm1.regs .rbx _ bx).trans ((ldG rfl hmG (by decide)).trans h.tc.w48), (hm1.regs .r12 _ r12).trans rfl,
      (hm1.regs .r15 _ r15).trans ((eval_ptr rfl 648).trans rfl)⟩)
  · ok_split wZ2_ok with kp0 ax0 bx0 cx0 sp0 r120 r150 ww0 rg0 kp1 ax1 bx1 cx1 dx1 si1 di1 sp1 r121 r141 r151 ret1
      ww1 rg1
    have hcond : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = true ↔
        task + 1 = bHi m b := by
      show decide ((Sym.load 0 160 8).eval (EZ k m st) = (Sym.load 0 152 8).eval (EZ k m st)) = true ↔ _
      rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), h.tc.w160, h.tc.c2.c152]
      simp only [decide_eq_true_eq]
      have h1 := bHi_lt m b
      have h2 := h.tc.hi
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine walk_thenW hp wZ2 hwf (by walk_ret)
      (allWithin_box wZ2 wZ2_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
        ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- The next task's head.
      have hne : task + 1 ≠ bHi m b := fun e => by
        have h1 : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = false := by
          simpa [CondsOk, AllOf, SBool.eval] using hc
        rw [hcond.mpr e] at h1
        cases h1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww0 (by decide) h.tc.cf
      have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
        simp only [limX_cons] at hp
        rcases hp with hp | hp
        · exact .inl (by omega)
        · exact absurd hp limX_nil) (hnew _ st1 hm1 rg0 (.tail _ (.tail _ (.head _))))
      have h2 := h.tc.hi
      exact .done _ (.inr ⟨rfl, .inl ⟨hpc1, (hm1.regs .rbx _ bx0).trans ((ldG rfl hmG (by decide)).trans h.tc.w160),
        by have := h.tc.lo; omega, by omega, ⟨(hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32),
          (keep_reg hm1 kp0 .rbp (by simp)).trans h.tc.rbp, hcf1, tm.cst⟩, tm.c2,
        fun t' ht' c hc' w hw => by
          have := tm.msg t' ht' c hc' w hw
          simp only [show t' < 2 + 1 by omega, ↓reduceIte] at this
          exact this, done_of tm⟩⟩)
    · -- The block's tail.
      have he : task + 1 = bHi m b := by
        have h1 : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = true := by
          simpa [CondsOk, AllOf, SBool.eval] using hc
        exact hcond.mp h1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww1 (by decide) h.tc.cf
      have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
        simp only [limX_cons] at hp
        rcases hp with hp | hp | hp
        · refine .inr ⟨by omega, by omega, ?_⟩
          unfold Prot
          omega
        · exact .inl (by omega)
        · exact absurd hp limX_nil) (hnew _ st1 hm1 rg1 (.tail _ (.tail _ (.tail _ (.head _)))))
      have hdn := done_of tm
      rw [he] at hdn
      refine .done _ (.inr ⟨rfl, .inr ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
        (hm1.regs .rdi _ di1).trans (eval_ptr rfl 1312), (hm1.regs .rsi _ si1).trans (eval_ptr rfl 512),
        (hm1.regs .rdx _ dx1).trans rfl, ?_, (keep_reg hm1 kp1 .rbp (by simp)).trans h.tc.rbp, ?_,
        (hm1.regs .r15 _ r151).trans (eval_ptr rfl 1312), hcf1, tm.cst, fun t' ht' c hc' w hw => ?_, hdn⟩⟩)
      · rw [hm1.regs .rbx _ bx1]
        show BinOp.apply .add .W64 ((Sym.load 0 104 8).eval (EZ k m st)) (BinOp.apply .shl .W64
          (BinOp.apply .add .W64 ((Sym.load 0 136 8).eval (EZ k m st)) (BinOp.apply .mul .W64
            ((Sym.load 0 136 8).eval (EZ k m st)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = outA m b
        rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), h.tc.cst.c104, h.tc.c2.c136, outA_eval]
        rfl
      · rw [hm1.regs .r14 _ r141]
        show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval (EZ k m st)) (BitVec.ofNat 64 1) = _
        rw [ldG rfl hmG (by decide), h.tc.c2.c136, addN]
      · have := tm.msg t' ht' c hc' w hw
        simp only [show t' < 2 + 1 by omega, ↓reduceIte] at this
        rw [this, he]
        exact msgTo_hi m b t' c w

end

end

end X86.Pilot.NC13BodyZ
