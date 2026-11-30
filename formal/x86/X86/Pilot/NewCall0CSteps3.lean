module

public import X86.Pilot.NewCall0CNs
public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0CW102
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's announced scalars, after `next_scalar` (102), iterations 0 to 6

`toJ`: the error's store (`InvalidChild`'s words, nothing owned) when the replay fails. `s102_j` for `j < 7`
(`NewCall0CW102`'s walks): the tag zero (the scalar in the stream), the scalar stored at frame `2256 + 16 j`, back to
the loop's head with the transcript in state `j + 1`; the tag one (the stream short), the error.
-/

namespace X86.Pilot.NewCall0CSteps3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW102 X86.Pilot.NewCall0CModel

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- The tag's test. -/
theorem tag_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = decide (v ≠ 0) := by
  show (!(CmpOp.apply .eq .W8 ((Sym.load 0 592 1).eval E) (BitVec.ofNat 64 0))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- **The error's store**: `InvalidChild`'s words when the slot's model is the error. -/
theorem toJ {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 1628)) (hB : CB m i d0 st)
    (h12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232)
    (h13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1)
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551615)
    (h8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 2) (hn : chRes m i = none) : JC k m i d0 st :=
  ⟨hpc, h12, h13, hbp, hB.rsp, hB.cf, hB.cst, hB.c1176, hB.fr, hB.kp, hB.lv,
    rvc_none hn (by show [st.data.regs.get64 .r15, st.data.regs.get64 .r8] = errWs; rw [h15, h8]; rfl),
    fun x hx => by rw [blc_none hn] at hx; exact absurd hx List.not_mem_nil⟩

/-- **Iteration 0** after `next_scalar` (102). -/
theorem s102_0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 0 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (0 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_0 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 0), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_0_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 0 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_0.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2256 : Nat), (2272 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2256 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2272 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2256) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2264) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 1** after `next_scalar` (102). -/
theorem s102_1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 1 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (1 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_1 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 16), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_1_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 1 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_1.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2272 : Nat), (2288 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2272 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2288 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2272) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2280) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 2** after `next_scalar` (102). -/
theorem s102_2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 2 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (2 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_2 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 32), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_2_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 2 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_2.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2288 : Nat), (2304 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2288 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2304 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2288) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2296) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 3** after `next_scalar` (102). -/
theorem s102_3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 3 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (3 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_3 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 48), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_3_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 3 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_3.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2304 : Nat), (2320 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2304 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2320 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2304) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2312) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 4** after `next_scalar` (102). -/
theorem s102_4 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 4 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (4 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_4 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 64), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_4_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 4 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_4.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2320 : Nat), (2336 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2320 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2336 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2320) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2328) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 5** after `next_scalar` (102). -/
theorem s102_5 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 5 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (5 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_5 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 80), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_5_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 5 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_5.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2336 : Nat), (2352 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2352 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2336) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2344) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **Iteration 6** after `next_scalar` (102). -/
theorem s102_6 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hX : X102 k m i d0 6 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (6 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S102_6 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 96), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_6_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 sp1 r121 r131 r151 l1a l1b
    ww1 rg1
  by_cases hL : 6 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 0 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    walk_open hp w102_6 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr : w102_6.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hfr : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (2352 : Nat), (2368 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 2352 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2368 := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    refine .done _ (.inr (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide) hsp, by omega,
      (reg_of hm1 r121).trans (eval_ptr rfl 1232), (reg_of hm1 r131).trans (eval_ptr rfl 1247),
      (reg_of hm1 r151).trans (eval_ptr rfl 592), (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide,
      (reg_of hm1 bx1).trans (by rfl), (reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14, by omega,
      tT.keep hpre hf1 (fun q hq => .inr (by have := hfr q hq; omega)),
      hX.an.snoc hpre (by decide) hf1 (fun q hq => .inr (by have := hfr q hq; omega)) ?_ ?_,
      (w40_walk hpre hm1 hwf ww1 rfl (by decide)).trans hX.w40⟩))
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2352) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1a]
      show E.load 0 600 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc0
    · show word st1.data.dmem (R m + BitVec.ofNat 64 2360) = _
      rw [Sym.Match.word hm1 hwf hr rfl (by decide), l1b]
      show E.load 0 608 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      exact tc1
  · have hb : (Sym.load 0 592 1).eval E = BitVec.ofNat 64 1 := by
      show E.load 0 592 1 = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_6 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    rotate_left
    · exfalso
      have h := hc1.1
      change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
      rw [tag_eval (by decide) hb] at h
      exact absurd h (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

end

end X86.Pilot.NewCall0CSteps3
