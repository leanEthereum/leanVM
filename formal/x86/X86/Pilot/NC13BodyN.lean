module

public import X86.Pilot.NC13BodyKit
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the group's end

From a group's end to the next group's head or the reduction (`s164`, `wN`), from `add_message`'s return to the
group's end (`s250`, `wA`), and from the second `add_message` of the `None` arm to the next half group or the group's
end (`s291`, `wJ i`).
-/

namespace X86.Pilot.NC13BodyN

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13BodyInv
  X86.Pilot.NC13BodyKit
open X86.Pilot.GkrMsgModel (addA)

@[expose] public section

/-! ## Groups' addresses -/

theorem nGr_lt (m : MachineData) (t task : Nat) : 1024 * nGr m t task < 2 ^ 64 := by
  unfold nGr
  have := ((chN m t task <<< 4) &&& BitVec.ofNat 64 (2 ^ 64 - 1024)).isLt
  omega

theorem grA_succ (m : MachineData) (t task j : Nat) :
    BitVec.ofNat 64 1024 + grA m t task j = grA m t task (j + 1) := by
  unfold grA
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

theorem grA_inj {m : MachineData} {t task j j' : Nat} (hj : j ≤ nGr m t task) (hj' : j' ≤ nGr m t task)
    (h : grA m t task j = grA m t task j') : j = j' := by
  unfold grA at h
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
  have := nGr_lt m t task
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- Block `b`'s group, from a cut's facts. -/
theorem grp_of {m : MachineData} {b task t J j : Nat} {d : MachineData} (h : TC m b task t J d) (ht : t < 3)
    (hj : j < nGr m t task) : Grp m b task t j :=
  ⟨h.ge, h.lt, h.lo, h.hi, ht, hj⟩

/-! ## The `None` arm's terms -/

theorem grpAcc_none {m : MachineData} {t task j : Nat} (hnp : pad m t task j = false) (hrs : rSome m = false)
    (heq : eqS m ≠ 0) (c : Nat) :
    grpAcc m t task j c = addA (halfA m t (gK m task j * 2) c) (halfA m t (gK m task j * 2 + 1) c) := by
  have he : (eqS m == 0) = false := by simpa using heq
  simp only [grpAcc, hnp, he, hrs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem accH_two {m : MachineData} {t task j : Nat} (hnp : pad m t task j = false) (hrs : rSome m = false)
    (heq : eqS m ≠ 0) (c : Nat) : accH m t task j 2 c = accTo m t task (j + 1) c := by
  rw [accTo_succ, grpAcc_none hnp hrs heq]
  funext e c' q
  simp only [accH, kH, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
    List.foldl_append, addA, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, BitVec.xor_assoc]

theorem wN_w : writesWithin wN.S0 [] = true := by decide +kernel
theorem wA_w : writesWithin wA.S0 [] = true := by decide +kernel
theorem wJ_w : writesWithin wJ0.S0 [] = true ∧ writesWithin wJ1.S0 [] = true := by decide +kernel

section
variable [XHostV]

/-- The walks' environment from a cut: the frame alone. -/
abbrev EF (m : MachineData) (st : MachineState) : Env := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) 0

theorem wfF {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) : (EF m st).WF := by
  obtain ⟨hmG, hnG⟩ := mapG0 hpre hk
  exact Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [EF])

theorem matchF {m : MachineData} (hpre : Pre m) {st : MachineState} (hsp : rspOf st.data = G m + BitVec.ofNat 64 32) :
    Match (EF m st) SF st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have h0 : Match (EF m st) (init [2368] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)

/-- **The group's end**: the next group's head, or after the last the reduction. -/
theorem s164 {k : Nat} (hp : Placed code k) : S164 k := by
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
  refine walk_then hp wN hwf (by walk_ret) h.pc (matchF hP h.tc.rsp) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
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
theorem s250 {k : Nat} (hp : Placed code k) : S250 k := by
  intro m hpre b task t j st h
  have hP := hpre.toPre
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  ok_split wA_ok with cs kp dx sp mem rg
  refine walk_then hp wA hwf (by walk_ret) h.pc (matchF hP h.tc.rsp) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
theorem s291 {k : Nat} (hp : Placed code k) : S291 k := by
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
    refine walk_then hp wJ0 hwf (by walk_ret) h.pc (hS 0 (by decide) h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
    refine walk_then hp wJ1 hwf (by walk_ret) h.pc (hS 1 (by decide) h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
