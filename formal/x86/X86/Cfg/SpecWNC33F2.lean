module

public import X86.Pilot.NC33F2e
public import X86.Cfg.SpecWNC33F1
public import X86.Cfg.SpecWLeaf

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the `F128` arm's products and `G`

Each walk writes only the frame (`covF`), the stores also chunk `i` (`covFO`); `mul_unreduced`'s and `reduce`'s
windows are parts of the frame (`inF`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **`mul_unreduced`** of the 128 bytes at `a` (read only) by the frame's at `r` into the frame at `o`, from a call
leaf with RSP 120 into the frame. -/
theorem mucallW {k i0 : Nat} (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
  {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call mulL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) {a : BitVec 64}
    (hsi : st1.data.regs.get64 .rsi = a) (hamap : Mapped m.dmem a 128) (hanw : NoWrap a 128)
    (haK : Apart a 128 (T m) 1376) (haO : Apart a 128 (oA m) (oN m)) (hal : a.toNat % 32 = 0) {r o : Nat}
    (hdx : st1.data.regs.get64 .rdx = Fb m + BitVec.ofNat 64 r)
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o)
    (hr : r + 128 ≤ 1280) (ho : o + 256 ≤ 1280) (hro : r + 128 ≤ o ∨ o + 256 ≤ r) (hr1 : 128 ≤ r) (ho1 : 128 ≤ o)
    (hra : r % 32 = 0) (hoa : o % 32 = 0) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, ∀ q < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (o + aoff e c q)) =
        (kar c (pr m.dmem a e).1 (pr m.dmem a e).2 (word st1.data.dmem (Fb m + BitVec.ofNat 64 (r + 16 * e)))
          (word st1.data.dmem (Fb m + BitVec.ofNat 64 (r + 16 * e + 8)))).extractLsb' (64 * q) 64) →
      SameOutside st1.data.dmem st2.data.dmem (FR m o (o + 256)) → Saved st1.data st2.data →
      Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have aK := haK
  have a0 := hanw
  unfold Apart at aK
  unfold NoWrap at a0
  have hP : MulUnreduced.Pre st1.data := by
    have e1 : MulUnreduced.selfOf st1.data = a := hsi
    have e2 : MulUnreduced.rhsOf st1.data = Fb m + BitVec.ofNat 64 r := hdx
    have e3 : MulUnreduced.outOf st1.data = Fb m + BitVec.ofNat 64 o := hdi
    have fr := frame_part hmF hnF (Kept.refl _) (o := r) (n := 128) hr (by decide)
    have fo := frame_part hmF hnF (Kept.refl _) (o := o) (n := 256) ho (by decide)
    have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
    have nr := frame_nat hnF (o := r) (by omega)
    have no := frame_nat hnF (o := o) (by omega)
    have nk := frame_nat hnF (o := 120) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [e1, e2, e3, hsp]
    · exact hamap.of_kept hk
    · exact hanw
    · exact fr.1
    · exact fr.2
    · exact fo.1
    · exact fo.2
    · exact fk.1
    · exact fk.2
    · exact hal
    · rw [nr]; omega
    · rw [no]; omega
    · unfold Apart; rw [nr]; omega
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
    · exact frame_apart hnF hr ho (by decide) (by decide) hro
    · exact frame_apart hnF hr (by decide) (by decide) (by decide) (by omega)
    · exact frame_apart hnF ho (by decide) (by decide) (by decide) (by omega)
  refine call_leafW hpc hmul hP (fun p h => inF hpre ho p (by rw [← hdi]; exact h)) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc q hq => ?_) ?_ hsv2
  · have h := hv e he c hc q hq
    unfold MulUnreduced.outOf MulUnreduced.aW MulUnreduced.bW MulUnreduced.selfOf MulUnreduced.rhsOf at h
    rw [hdi, hsi, hdx, fbo, fbo, fbo] at h
    rw [show o + aoff e c q = o + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h,
      roW hpre hie hB.frame hanw haO haK (o := 16 * e + 8 * 0) (by omega),
      roW hpre hie hB.frame hanw haO haK (o := 16 * e + 8 * 1) (by omega)]
    simp only [pr, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc]
  · refine hf2.mono fun p h => ?_
    rw [show MulUnreduced.outOf st1.data = Fb m + BitVec.ofNat 64 o from hdi] at h
    exact fr_of_in hpre ho h

/-- **`reduce`** of the frame's 256 bytes at 736 into its 128 at 480, from a call leaf with RSP 120. -/
theorem redcallW {k i0 : Nat} (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
  {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call redL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hsi : st1.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 736)
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 480) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (480 + (16 * e + 8 * c))) =
        red64 (word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c 0)))
          (word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c 1)))) →
      SameOutside st1.data.dmem st2.data.dmem (FR m 480 608) → Saved st1.data st2.data →
      Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  have rK : Apart AccReduce.T 16 (T m) 1376 := hpre.rK
  have r0 := hpre.rNw
  unfold Apart at rK
  unfold NoWrap at r0
  have hP : AccReduce.Pre st1.data := by
    have e1 : AccReduce.accOf st1.data = Fb m + BitVec.ofNat 64 736 := hsi
    have e2 : AccReduce.outOf st1.data = Fb m + BitVec.ofNat 64 480 := hdi
    have fa := frame_part hmF hnF (Kept.refl _) (o := 736) (n := 256) (by decide) (by decide)
    have fo := frame_part hmF hnF (Kept.refl _) (o := 480) (n := 128) (by decide) (by decide)
    have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
    have na := frame_nat hnF (o := 736) (by decide)
    have no := frame_nat hnF (o := 480) (by decide)
    have nk := frame_nat hnF (o := 120) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.rMap.of_kept hk, hpre.rNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [e1, e2, hsp]
    · exact fa.1
    · exact fa.2
    · exact fo.1
    · exact fo.2
    · exact fk.1
    · exact fk.2
    · rw [roW0 hpre hie hB.frame hpre.rNw hpre.oR.symm hpre.rK (by decide)]; exact hpre.r0
    · rw [roW hpre hie hB.frame hpre.rNw hpre.oR.symm hpre.rK (by decide)]; exact hpre.r1
    · rw [na]; omega
    · rw [no]; omega
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold Apart; rw [na]; omega
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
  refine call_leafW hpc hred hP (fun p h => inF hpre (o := 480) (n := 128) (by decide) p (by rw [← hdi]; exact h)) fun
    st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc => ?_) ?_ hsv2
  · have h := hv e he c hc
    unfold AccReduce.outOf AccReduce.accW AccReduce.accOf at h
    rw [hdi, hsi, fbo, fbo, fbo] at h
    exact h
  · refine hf2.mono fun p h => ?_
    rw [show AccReduce.outOf st1.data = Fb m + BitVec.ofNat 64 480 from hdi] at h
    exact fr_of_in hpre (by decide) h

/-- **`alpha F`.** -/
theorem s88W {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P88 k m i st) :
    Eventually (wstep (Wt m)) (P95 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 95)).toBitVec
  ok_split wM1_ok with hsp hkp hbx h15 h14 hdi hsi hdx hww hrg
  refine walk_thenW hp wM1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wM1 wM1_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, 128 ≤ o → o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf1 (by omega) fun p hp => by
    have := fr120 hp; unfold FR at this; omega
  refine mucallW hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 168 (by decide)).trans hP.af.bs.cst.c168)) hpre.aMap hpre.aNw hpre.aK
    hpre.oAl.symm hpre.aAl ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1120))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 480)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) ∨
      FR m 480 (480 + 256) p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · have := fr120 hp; unfold FR at *; omega
    · unfold FR at *; omega
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hP.rax),
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans hP.rdx),
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 480)),
    xs_keep hpre (by omega) hP.xs (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at *; omega
      · unfold FR at *; omega), fun e he c hc q hq => ?_⟩
  rw [hv e he c hc q hq, hw1 _ (by omega) (by omega), hw1 _ (by omega) (by omega), (hP.fs e he).1,
    show 1120 + 16 * e + 8 = 1128 + 16 * e by omega, (hP.fs e he).2]
  rfl

/-- **`beta X F`.** -/
theorem s95W {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P95 k m i st) :
    Eventually (wstep (Wt m)) (P99 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 99)).toBitVec
  ok_split wM2_ok with hsp hkp hdi hsi hdx hww hrg
  refine walk_thenW hp wM2 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wM2 wM2_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, 128 ≤ o → o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf1 (by omega) fun p hp => by
    have := fr120 hp; unfold FR at this; omega
  refine mucallW hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 160 (by decide)).trans hP.af.bs.cst.c160)) hpre.bMap hpre.bNw hpre.bK
    hpre.oB.symm hpre.bAl ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) ∨
      FR m 224 (224 + 256) p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · have := fr120 hp; unfold FR at *; omega
    · unfold FR at *; omega
  have hk2 : ∀ o, 480 ≤ o → o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre (hf1.trans hf2) (by omega)
    fun p hp => by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at this; omega
      · unfold FR at hp; omega
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15),
    (hsv2.1 .r14 rfl).trans ((hkr .r14 (by simp)).trans hP.r14), fun e he c hc q hq => ?_,
    fun e he c hc q hq => ?_⟩
  · rw [hk2 _ (by omega) (by have := aoff_lt he hc hq; omega)]
    exact hP.a1 e he c hc q hq
  · rw [hv e he c hc q hq, hw1 _ (by omega) (by omega), hw1 _ (by omega) (by omega), (hP.xs e he).1,
      show 992 + 16 * e + 8 = 1000 + 16 * e by omega, (hP.xs e he).2]
    rfl

/-- **The sum's `reduce`.** -/
theorem s99W {k : Nat} (hp : Placed code k) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P99 k m i st) :
    Eventually (wstep (Wt m)) (P127 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 127)).toBitVec
  have hrc := wRd_ok
  unfold redCall at hrc
  ok_split hrc with hsp hkp hdi hsi hst hww hrg
  refine walk_thenW hp wRd hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wRd wRd_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128), (0, 736, 992)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m 736 992 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega) (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wRd.S0.mem 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0)
        (Host.addrOf (k + 127)).toBitVec) := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hsum : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c q)) =
      accX m i e c q ^^^ accF m i e c q := fun e he c hc q hq => by
    have hw : 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) < 256 := by omega
    have h := beq_iff_eq.mp (List.all_eq_true.mp hst _ (List.mem_range.mpr (show
      8 * (e / 2) + 4 * c + 2 * (e % 2) + q < 32 by omega)))
    rw [show 736 + aoff e c q = 736 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) by unfold aoff; omega,
      hw1 _ (by omega), h]
    show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval _) ((Sym.load 0 _ 8).eval _) = _
    rw [hl _ (by omega), hl _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 224 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 224 + aoff e c q by unfold aoff; omega,
      show 480 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 480 + aoff e c q by unfold aoff; omega,
      hP.a2 e he c hc q hq, hP.a1 e he c hc q hq]
  refine redcallW hred hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 736)) ((hm1.regs .rdi _ hdi).trans hP.r14)
    fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · unfold FR at *; omega) ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15), fun e he c hc => ?_⟩
  rw [hv e he c hc, hsum e he c hc 0 (by decide), hsum e he c hc 1 (by decide)]
  rfl

/-- **To `G`'s loop.** -/
theorem s127W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P127 k m i st) : Eventually (wstep (Wt m)) (P130 k m i 0) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp 0
  ok_split wG0_ok with hsp hkp hax hcx h8 hmem hrg
  refine walk_thenW hp wG0 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wG0 wG0_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)),
    (hkr .rbx (by simp)).trans hP.rbx, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ hax,
    hm1.regs .rcx _ hcx, (hm1.regs .r8 _ h8).trans ((hl 176 (by decide)).trans hP.af.bs.cst.c176), hd ▸ hP.rd,
    fun e he => absurd he (Nat.not_lt_zero _)⟩

/-- **A turn of `G`'s loop**: past the lane's end, a zero coefficient; else to the read. -/
theorem sA2W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P130 k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => P130 k m i (j + 1) st' ∨ P134 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA2_some hj
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  unfold a2Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 cx0 kp0 wa0 wb0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 si1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA2 hpre hP.af.bs 0
  have hm : Match E (SA2 j) st.data := matchA2 hpre hP.af hP.rax hP.rcx 0
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl m i).2) hP.r15
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wA2_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := gE_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 224 + 16 * j, 240 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (224 + 16 * j) (240 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0, hm1.regs .rcx _ cx0, (hkr .r8 (by simp)).trans hP.r8,
      rd_keep hpre hP.rd hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      gs_succ (gs_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
    · rw [hw1 _ (by omega), wa0, hz]; rfl
    · rw [hw1 _ (by omega), wb0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (gl m i).2.toNat := by
      have h : (ncS j .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    simp only [beq_iff_eq] at h2 h3
    refine ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2, hm1.regs .rcx _ h3,
      (hm1.regs .r8 _ (beq_iff_eq.mp (List.all_eq_true.mp h4 .r8 (by simp)))).trans hP.r8,
      (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **A read of `G`.** -/
theorem sB2W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P134 k m i j st) : Eventually (wstep (Wt m)) (P130 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB2_some hj
  unfold b2Leaf at hok
  ok_split hok with s0 rg sp ax cx kp w0 w1 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16),
    (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfB2 hpre hP.af.bs hP.af.nstk hP.hin 0
  have hm : Match E (SB2 j) st.data := matchB2 hpre hP.af hP.rbx hP.rsi hP.rax hP.rcx 0
  obtain ⟨e0, e1⟩ := elemWG hpre hP.af hP.hin 0
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wB2_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 224 + 16 * j, 240 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (224 + 16 * j) (240 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax, hm1.regs .rcx _ cx, (hkr .r8 (by simp)).trans hP.r8,
    rd_keep hpre hP.rd hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    gs_succ (gs_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
  · rw [hw1 _ (by omega), w0, e0]
  · rw [hw1 _ (by omega), w1, e1]

/-- **The last turn of `G`'s loop**: past the lane's end, the store; else to the read. -/
theorem sA2LW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P130 k m i 7 st) :
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st' ∨ P134 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA2 hpre hP.af.bs 0
  have hm : Match E (SA2 7) st.data := matchA2 hpre hP.af hP.rax hP.rcx 0
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl m i).2) hP.r15
  have h0 := wA2L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  ok_split wA2L_2 with si1 cx1 ax1 sp1 kp1 m1 rg1
  refine walk_thenW hp wA2L hwf (by walk_ret)
    (allWithin_cov wA2L wA2L_w (covFO hpre hP.af.bs.ge hP.af.bs.lt rfl (r := 1) rfl (by decide))) hP.pc hm
      ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hz := gE_oor (hnc.mp hcs.2.1)
    exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl) (by rw [hz]; rfl)).1 hpc1 hcs.1
  · have hz := gE_oor (hnc.mp hcs.2.1)
    exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl) (by rw [hz]; rfl)).2 hpc1 hcs.1
  · have hin : cI m i + 7 < (gl m i).2.toNat := by
      have h : (ncS 7 .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1, hm1.regs .rcx _ cx1, (hkr .r8 (by simp)).trans hP.r8,
      (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **The last read of `G`**, the store. -/
theorem sB2LW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P134 k m i 7 st) : Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + 7)), 16),
    (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfB2 hpre hP.af.bs hP.af.nstk hP.hin 0
  have hm : Match E (SB2 7) st.data := matchB2 hpre hP.af hP.rbx hP.rsi hP.rax hP.rcx 0
  obtain ⟨e0, e1⟩ := elemWG hpre hP.af hP.hin 0
  have h0 := wB2L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  refine walk_thenW hp wB2L hwf (by walk_ret)
    (allWithin_cov wB2L wB2L_w (covFO hpre hP.af.bs.ge hP.af.bs.lt rfl (r := 2) rfl (by decide))) hP.pc hm
      ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0 e1).1 hpc1 hcs.1
  · exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0 e1).2 hpc1 hcs.1

end

end

end X86.Pilot.NC33Model
