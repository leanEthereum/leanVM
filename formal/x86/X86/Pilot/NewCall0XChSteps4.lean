module

public import X86.Pilot.NewCall0XChSteps1
public import X86.Pilot.NewCall0XChKit4
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the frees

`t317`: the inputs freed. `t388`: the digests freed. `t393`: the running chains freed. Each refutes the path
without the call by the block's nonzero size.
-/

namespace X86.Pilot.NewCall0XChSteps4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush

@[expose] public section

variable [AllocModel] [XHost]

/-- **The inputs freed** (317 to 321). -/
theorem t317 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : T317 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hY := hX.yd
  have hB := hY.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 321)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hcap : word st.data.dmem (SP m + BitVec.ofNat 64 96) ≠ 0 := fun h0 =>
    hY.dv.pos (by unfold capAt; rw [h0]; rfl)
  ok_split w317_ok with kp0 sp0 mem0 kp1 di1 sp1 ra1 ww1 rg1
  walk_open hp w317 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    replace hc1 : E.load 0 72 8 = BitVec.ofNat 64 0 := hc1
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 56, hY.w56] at hc1
    exact absurd hc1 hcap
  · have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hFB := hY.dv.blk.1
    have hsv : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h | h <;> simp [h])
    refine fc_call hfree hpre hB (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans hY.rbx) hpc1
      fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have hF1 := (c1.fb hFB fun x hx => absurd hx List.not_mem_nil).1
    have c := chg_trans c1 (chg_free hpre hB hF1 hlv2 hk2 hf2)
    have hfo := fo_free hpre hB hFB (s := stack)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hL : ∀ x ∈ ([] ++ [(ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96),
        capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)]), OB m i d0 st.data.dmem x.1 x.2 := fun x hx => by
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hY.dv.blk
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hY.yr.yb c (yk_or (yk_walk (by decide)) (yk_out hfo)) (hb_apart hL)
    have hr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h <;> subst h <;> rfl)).trans (hsv q hq)
    have h32 := kf_word hpre c.sf (hkf (o := 32) (by decide))
    have h40 := kf_word hpre c.sf (hkf (o := 40) (by decide))
    obtain ⟨hO15, hk15⟩ := c.ob hX.blk hb2 fun x hx => by
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hX.sepD
    have hyb := yb_chg hpre hY.yr.yb hB2 hH2 c.sf (yk_or (yk_walk (by decide)) (yk_out hfo)) hY.yr.yb.lt
    refine .done _ ⟨hpc2, ⟨⟨hyb, (kf_word hpre c.sf (hkf (by decide))).trans hY.yr.f48, ?_, hY.yr.ne,
      rb_chg c hY.yr.rb h32 h40 hb2 fun x hx => ?_⟩, by rw [hr .r14 (by simp)]; exact hY.r14,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hY.ends, by rw [hr .r12 (by simp)]; exact hY.r12,
      by rw [hr .r15 (by simp)]; exact hO15, ?_, by rw [hr .r15 (by simp)]; exact dg_kb hk15 (by decide) hX.dg⟩, ?_⟩
    · rw [hr .r13 (by simp), hY.yr.r13]
      unfold pR
      rw [h32]
    · simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hY.dv.sep.symm
    · unfold pR cR
      rw [hr .r15 (by simp), h32, h40]
      exact hX.sepR
    · rw [hr .rbp (by simp), hX.rbp, h40]

/-- **The digests freed** (388 to 393). -/
theorem t388 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : T388 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hn0 : nR m i f ≠ 0 := fun h => hX.ne (List.eq_nil_of_length_eq_zero h)
  have hn58 := nR_le m i f
  ok_split w388_ok with kp1 di1 sp1 ra1 ww1 rg1
  walk_open hp w388 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    have hne : st.data.regs.get64 .rbp ≠ 0 := by
      rw [hX.rbp]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hn0 this
    exact absurd hc1 (NewCall0XChKit2.and_self_ne hne)
  · have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hFB := hX.gblk.1
    have hsv : ∀ q ∈ [Reg64.rbp, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h <;> simp [h])
    refine fc_call hfree hpre hB (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (reg_of hm1 di1) hpc1
      fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have hF1 := (c1.fb hFB fun x hx => absurd hx List.not_mem_nil).1
    have c := chg_trans c1 (chg_free hpre hB hF1 hlv2 hk2 hf2)
    have hfo := fo_free hpre hB hFB (s := stack)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hL : ∀ x ∈ ([] ++ [(st.data.regs.get64 .rbx, 16 * nR m i f)]), OB m i d0 st.data.dmem x.1 x.2 :=
      fun x hx => by
        simp only [List.nil_append, List.mem_singleton] at hx
        subst hx
        exact hX.gblk
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hX.yb c (yk_or (yk_walk (by decide)) (yk_out hfo)) (hb_apart hL)
    have hr14 : st2.data.regs.get64 .r14 = st.data.regs.get64 .r14 := (hcs .r14 rfl).trans (hsv .r14 (by simp))
    have h32 := kf_word hpre c.sf (hkf (o := 32) (by decide))
    have h40 := kf_word hpre c.sf (hkf (o := 40) (by decide))
    refine .done _ ⟨hpc2, yb_chg hpre hX.yb hB2 hH2 c.sf (yk_or (yk_walk (by decide)) (yk_out hfo)) hX.yb.lt,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
      (kf_word hpre c.sf (hkf (by decide))).trans hX.f48, hX.ne,
      rb_chg c hX.rb h32 h40 hb2 fun x hx => ?_, ?_⟩
    · simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hX.sepG.symm
    · rw [hr14, hX.r14v]
      unfold pR
      rw [h32]

/-- **The running chains freed** (393 to 401). -/
theorem t393 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : T393 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 401)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w393_ok with kp1 di1 r121 r131 sp1 ra1 ww1 rg1
  walk_open hp w393 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    replace hc1 : E.load 0 56 8 = BitVec.ofNat 64 0 := hc1
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 40] at hc1
    exact (hX.rb.pos (by rw [hc1]; rfl)).elim
  · have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hFB := hX.rb.blk.1
    refine fc_call hfree hpre hB (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans hX.r14v) hpc1
      fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have hF1 := (c1.fb hFB fun x hx => absurd hx List.not_mem_nil).1
    have c := chg_trans c1 (chg_free hpre hB hF1 hlv2 hk2 hf2)
    have hfo := fo_free hpre hB hFB (s := stack)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hL : ∀ x ∈ ([] ++ [(word st.data.dmem (SP m + BitVec.ofNat 64 32),
        (word st.data.dmem (SP m + BitVec.ofNat 64 40)).toNat * 8)]), OB m i d0 st.data.dmem x.1 x.2 :=
      fun x hx => by
        simp only [List.nil_append, List.mem_singleton] at hx
        subst hx
        exact hX.rb.blk
    obtain ⟨hH2, -⟩ := hat_chg hpre hX.yb c (yk_or (yk_walk (by decide)) (yk_out hfo)) (hb_apart hL)
    refine .done _ ⟨hpc2, yb_chg hpre hX.yb hB2 hH2 c.sf (yk_or (yk_walk (by decide)) (yk_out hfo)) hX.yb.lt,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
      (kf_word hpre c.sf (hkf (by decide))).trans hX.f48,
      (hcs .r12 rfl).trans ((reg_of hm1 r121).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
      (hcs .r13 rfl).trans ((reg_of hm1 r131).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm))⟩

end

end X86.Pilot.NewCall0XChSteps4
