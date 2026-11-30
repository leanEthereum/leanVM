module

public import X86.Pilot.LayoutBuildQfDone

/-!
# `cpu::layout::build`: `QFillOk` from block 13

`wF` to the call (`qfD`), `dispatch_step` over `qfF`, to block 14 with every word of `q` zero.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildDWalks
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`QFillOk`**: from block 13 to block 14, `dispatch`'s and `New_call_21`'s contracts. -/
theorem qFillOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) (hd : DispatchKit.DispatchSpec D)
    (h21 : Spec (Labels.label X86.Code.F.New_call_21.sym) Filled.Pre Filled.Post)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32) : QFillOk D TP k := by
  intro m G Q st h h13
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk0 := h13.cf.kept
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 77)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 77)).toBitVec) SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h13.rsp.trans ((fB hN).symm.trans (eval_ptr rfl 8).symm), trivial⟩ trivial
      trivial trivial
  ok_split wF_ok with f_dx f_si f_di f_sp f_k f72 f272 f280 f_ww f_rg
  refine walk_then hp wF hwf (by walk_ret) h13.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hrg : wF.S0.regions[0]? = some 760 := by rw [f_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ f_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf f_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  obtain ⟨gV1, kp1, hl1⟩ := memStep h h13.gB h13.gV h13.kp hf1 fun a ha => b0X h ha
  obtain ⟨hQD, hdx, hcall⟩ := qfD h h13 hm1 hwf hlab
  have qs := h.ck.qSz
  -- The frame's words at the call.
  have cf13 : CallFrame m (F m) (ws m ++ [(16, progP m), (232, BitVec.ofNat 64 (qn m)),
      (368, BitVec.ofNat 64 (gpn m)), (376, G), (384, BitVec.ofNat 64 (gpn m)), (432, 0#64),
      (592, BitVec.ofNat 64 (cells m))]) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (h13.cf.words p) (h13.fw p), h13.cf.df, h13.cf.kept⟩
  have cf1a := cfW cf13 hm1 hwf f_ww rfl (by simp [wordsAvoid, sh, ws]) (by decide)
  have w72 := fword hm1 hwf rfl hrg (o := 64) (by decide)
  rw [f72] at w72
  have cf1 : CallFrame m (F m) (L14 m G) st1.data := ⟨fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1a.words p hp
    · rw [List.mem_singleton] at hp
      subst hp
      rw [w72]
      exact h13.r14, cf1a.df, cf1a.kept⟩
  have v0 : word st1.data.dmem (F m + BitVec.ofNat 64 432) = 0#64 := cf1a.words (432, 0#64) (by simp)
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 0) (by decide)
  have hout : ∀ s e p, DispatchKit.Family.out qfF st1.data s e p → s < e →
      InRange Q (8 * qn m) p ∧ 8 * s ≤ (p - Q).toNat ∧ (p - Q).toNat < 8 * e := fun s e p ho hs => by
    obtain ⟨he, hp⟩ := ho
    rw [show word st1.data.dmem (DispatchKit.dataOf st1.data + BitVec.ofNat 64 8) = Q from hQD.base] at hp
    rw [hQD.nn] at he
    have := outIdx hp (by omega)
    exact ⟨qf_sub hQD hs he hp, this.1, by omega⟩
  have outE : ∀ p, DispatchKit.Family.out qfF st1.data 0 (DispatchKit.nOf st1.data) p → m.dmem.get? p = none :=
    fun p ho => by
      by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        rw [hn0] at hp'
        unfold InRange at hp'
        omega
      · exact qNone h13.qB (hout 0 _ p ho (by omega)).1
  have hf := hN.f
  have r0 := hN.r0
  have top := hN.top
  have hPre : DispatchKit.Pre D qfF st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (h13.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, qfTasks h21 hQD hcall⟩
    · obtain ⟨-, hmp, hlt⟩ := wIn p hp
      rcases hx with hro | ho
      · rcases hro with hc | hv
        · rw [hdx] at hc
          have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega)).mp hc
          rw [toNat_add_ofNat _ _ (by rw [hf]; omega)] at this
          omega
        · rw [hQD.cell] at hv
          have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega)).mp hv
          rw [toNat_add_ofNat _ _ (by rw [hf]; omega)] at this
          omega
      · rw [outE p ho] at hmp
        exact absurd hmp (by decide)
    · obtain ⟨hQ, -, -⟩ := hout s e p ho hs
      refine ⟨⟨Nat.le_refl _, ?_⟩, hQD.oRo p hQ⟩
      show InRange (word st1.data.dmem (DispatchKit.dataOf st1.data + _) + _) _ p
      rw [hQD.base, hQD.nn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      exact hQ
    · obtain ⟨-, a1, a2⟩ := hout s1 e1 p ho1 h1
      obtain ⟨-, b1, b2⟩ := hout s2 e2 p ho2 h2
      omega
  refine DispatchKit.dispatch_step hd qfF cf1 hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => .done _ ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (l14_off p hp) hj
    rcases hx with ho | hw
    · rw [outE _ ho] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (l14_off p hp).1 (l14_off p hp).2 hj hw
  -- Back at block 14.
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hX2 : ∀ a, (DispatchKit.Family.out qfF st1.data 0 (DispatchKit.nOf st1.data) a ∨
      DispatchKit.Win D qfF st1.data a) → InRange (W D m) (wN D) a ∨ InRange base size a ∨ m.dmem.get? a = none :=
    fun a ha => ha.elim (fun ho => .inr (.inr (outE a ho))) fun hw => .inl (wWin a hw)
  have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hfr2 fun i hi hx => by
    rcases hx with ho | hw
    · by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        rw [hn0] at hp'
        unfold InRange at hp'
        omega
      · have hQ := (hout 0 _ _ ho (by omega)).1
        have hn : 8 * qn m ≠ 0 := by rw [hQD.nn] at hn0; omega
        obtain ⟨-, -, -, qnw, qg, -⟩ := h13.qB.2 hn
        exact not_inRange_of_apart qg.symm base_nw qnw hi hQ
    · exact not_inRange_of_apart ((h.wG.mono (by omega) (Nat.le_refl _)).symm) base_nw (h.wNw.mono (by omega)) hi
        (wWin _ hw)
  have kp2 : Keep D m st2.data.dmem :=
    ⟨(kp1.fr.trans hfr2).mono fun a ha => ha.elim id (hX2 a), fun q hq => (hl2 q).trans (kp1.lv q hq)⟩
  have hw2 : ∀ p ∈ L14 m G, word st2.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := hcf2.words
  have gV2 : GpAt m st2.data.dmem G := fun i hi => by
    have hn : 8 * gpn m ≠ 0 := by omega
    obtain ⟨-, -, -, gnw, -, gnone⟩ := h13.gB.2 hn
    rw [hfr2.word fun j hj hx => ?_]
    · exact gV1 i hi
    · have hjj : 8 * i + j < 8 * gpn m := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hX2 _ hx with hx' | hx' | hx'
      · have := mapAt (h.wMap.mono (by omega)) hx'
        rw [gnone _ hjj] at this
        exact absurd this (by decide)
      · exact not_inRange_of_apart ((h13.gB.2 hn).2.2.2.2.1) gnw base_nw hjj hx'
      · rcases hx with ho | hw
        · have hnq : DispatchKit.nOf st1.data ≠ 0 := by
            intro hn0
            obtain ⟨-, hp'⟩ := ho
            rw [hn0] at hp'
            unfold InRange at hp'
            omega
          have hQ := (hout 0 _ _ ho (by omega)).1
          have hqn : 8 * qn m ≠ 0 := by rw [hQD.nn] at hnq; omega
          have hA := List.pairwise_pair.mp h13.dj hn hqn
          exact apartNot hA gnw hQD.oNw (DispatchKit.inRange_self gnw hjj) hQ
        · have := mapAt (h.wMap.mono (by omega)) (wWin _ hw)
          rw [gnone _ hjj] at this
          exact absurd this (by decide)
  refine ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs .rbp rfl).trans ((keepR' hm1 f_k (by simp)).trans h13.rbp),
    (hcs .r12 rfl).trans ((keepR' hm1 f_k (by simp)).trans h13.r12),
    (hcs .r13 rfl).trans ((keepR' hm1 f_k (by simp)).trans h13.r13),
    (hcs .r15 rfl).trans ((keepR' hm1 f_k (by simp)).trans h13.r15),
    ⟨fun p hp => hw2 p (by simp only [L14, List.mem_append]; exact .inl (.inl hp)), hcf2.df, hcf2.kept⟩,
    fun p hp => ?_, h13.gB.keep (fun _ => (hl2 G).trans (hl1 G)) (hk01.trans hsv2.2.1), gV2,
    h13.qB.keep (fun _ => (hl2 Q).trans (hl1 Q)) (hk01.trans hsv2.2.1), fun j hjq => ?_, h13.dj, kp2,
    fun q hq => h13.lv q (by rwa [hl2 q, hl1 q] at hq)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hw2 _ (by simp [L14])
  · rw [qfJoin hQD hj j hjq, v0]; rfl

end

end

end X86.Pilot.LayoutBuild
