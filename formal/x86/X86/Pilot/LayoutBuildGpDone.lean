module

public import X86.Pilot.LayoutBuildGpOk

/-!
# `cpu::layout::build`: `GpOk` from block 6

`wG` to the call (`gpD`: what the dispatch entry knows), `dispatch_step` over `gpF`, the join's slots `g_pow(i)` as at
the entry (`gpowSame`), to block 7.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildDWalks
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- `g_powers`' block's bytes: fresh at the entry. -/
theorem gNone {m : MachineData} {d : DataMem} {G p : BitVec 64} (gB : Own m d G (8 * gpn m))
    (hp : InRange G (8 * gpn m) p) : m.dmem.get? p = none := by
  have hn : 8 * gpn m ≠ 0 := by intro h0; unfold InRange at hp; omega
  rw [inR_eq (p := G) (a := p)]
  exact (gB.2 hn).2.2.2.2.2 _ hp

/-- **What `g_powers`' dispatch entry knows**, from block 6 and `wG`. -/
theorem gpD {D k : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (tab : GpTab D m)
    {G : BitVec 64} {st st1 : MachineState} (h6 : At6 D k m G st) {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) wG.S0 st1.data)
    (hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret).WF) (kp1 : Keep D m st1.data.dmem) :
    GpD st1.data G (gpn m) ∧ DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 := by
  have hN := nums h
  obtain ⟨b0m, -, -⟩ := reg0 h
  have hk1 : Kept m.dmem st1.data.dmem := h6.cf.kept.trans (hm1.kept hwf)
  ok_split wG_ok with g_dx g_si g_bp g_sp g_k g272 g376 g384 g_ww g_rg
  have hrg : wG.S0.regions[0]? = some 760 := by rw [g_rg]; rfl
  have hdx : DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 :=
    (hm1.regs .rdx _ g_dx).trans ((eval_ptr rfl 272).trans (f_b0 m 264).symm)
  have w264 := fword hm1 hwf rfl hrg (o := 264) (by decide)
  rw [g272] at w264
  have gp := h.ck.gp
  have r0 := hN.r0
  have top := hN.top
  have hf := hN.f
  have cM : Mapped m.dmem (F m + BitVec.ofNat 64 264) 8 := by rw [f_b0]; exact b0m.shift (by decide)
  have cN : NoWrap (F m + BitVec.ofNat 64 264) 8 := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
    omega
  refine ⟨⟨by rw [hdx, w264]; exact h6.rax, ?_, gp, by rw [hdx]; exact cM.of_kept hk1, by rw [hdx]; exact cN,
    tab.lMap.of_kept hk1, tab.lNw, tab.hMap.of_kept hk1, tab.hNw, fun i hi => ?_, tab.mNw, tab.lh, ?_, ?_,
    fun p hp hro => ?_, ?_⟩, hdx⟩
  · unfold DispatchKit.nOf
    rw [show reg st1.data .rdi = reg st.data .rdi from keepR' hm1 g_k (by simp), h6.rdi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [tabSame h tab kp1 (.inr (.inr (DispatchKit.inRange_self tab.mNw (by simpa [GPow.mBytes] using hi))))]
    exact tab.mAt i hi
  · by_cases hn : 8 * gpn m = 0
    · rw [hn]; intro i hi; omega
    · exact (h6.gB.2 hn).2.2.1.of_kept (hm1.kept hwf)
  · by_cases hn : 8 * gpn m = 0
    · rw [hn]; unfold NoWrap; have := G.isLt; omega
    · exact (h6.gB.2 hn).2.2.2.1
  · have h0 := gNone h6.gB hp
    rcases hro with hc | hl | hh | hmt
    · rw [hdx] at hc
      have := mapAt cM hc
      rw [h0] at this
      exact absurd this (by decide)
    · have := mapAt tab.lMap hl; rw [h0] at this; exact absurd this (by decide)
    · have := mapAt tab.hMap hh; rw [h0] at this; exact absurd this (by decide)
    · have := mapAt (fun i hi => by rw [tab.mAt i (by simpa [GPow.mBytes] using hi)]; rfl) hmt
      rw [h0] at this
      exact absurd this (by decide)
  · unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ g_si]
    have hz := tab.lab
    have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_40.sym)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) =
          (Labels.label X86.Code.F.New_call_40.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_40.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl

/-- **`GpOk`**: from block 6 to block 7, `dispatch`'s and `New_call_40`'s contracts, the tables from `TP`. -/
theorem gpOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) (hd : DispatchKit.DispatchSpec D)
    (h40 : Spec (Labels.label X86.Code.F.New_call_40.sym) GPowersTask.Pre GPowersTask.Post)
    (htp : ∀ m, TP m → GpTab D m) : GpOk D TP k := by
  intro m G st h h6
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have tab := htp m h.tp
  have hk0 := h6.cf.kept
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec) SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h6.rsp.trans ((fB hN).symm.trans (eval_ptr rfl 8).symm), trivial⟩ trivial trivial
      trivial
  ok_split wG_ok with g_dx g_si g_bp g_sp g_k g272 g376 g384 g_ww g_rg
  refine walk_then hp wG hwf (by walk_ret) h6.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hrg : wG.S0.regions[0]? = some 760 := by rw [g_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ g_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf g_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  obtain ⟨kp1, hl1⟩ := memKeep h h6.kp hf1 fun a ha => b0W h ha
  obtain ⟨hGD, hdx⟩ := gpD h tab h6 hm1 hwf kp1
  have gp := h.ck.gp
  -- The frame's words at the call.
  have cf6 : CallFrame m (F m) (ws m ++ [(16, progP m), (592, BitVec.ofNat 64 (cells m))]) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (h6.cf.words p) (h6.fw p), h6.cf.df, h6.cf.kept⟩
  have cf1a := cfW cf6 hm1 hwf g_ww rfl (by simp [wordsAvoid, sh, ws]) (by decide)
  have w376 := fword hm1 hwf rfl hrg (o := 368) (by decide)
  have w384 := fword hm1 hwf rfl hrg (o := 376) (by decide)
  rw [g376] at w376
  rw [g384] at w384
  have cf1 : CallFrame m (F m) (L6 m G) st1.data := ⟨fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1a.words p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [w376]; exact h6.rdi
      · rw [w384]; exact h6.rax, cf1a.df, cf1a.kept⟩
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 152) (by decide)
  have hout : ∀ s e p, DispatchKit.Family.out gpF st1.data s e p → s < e →
      InRange G (8 * gpn m) p ∧ 8 * s ≤ (p - G).toNat ∧ (p - G).toNat < 8 * e := fun s e p ho hs => by
    obtain ⟨he, hp⟩ := ho
    rw [show word st1.data.dmem (DispatchKit.dataOf st1.data) = G from hGD.clo] at hp
    rw [hGD.nn] at he
    have := outIdx hp (by omega)
    exact ⟨gp_sub hGD hs he hp, this.1, by omega⟩
  have hPre : DispatchKit.Pre D gpF st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (h6.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, gpTasks h40 hGD⟩
    · obtain ⟨hW, hmp, hlt⟩ := wIn p hp
      rcases hx with hro | ho
      · rcases hro with hc | hl | hh | hmt
        · rw [hdx] at hc
          have hf := hN.f
          have r0 := hN.r0
          have top := hN.top
          have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega)).mp hc
          rw [toNat_add_ofNat _ _ (by rw [hf]; omega)] at this
          omega
        · exact apartNot tab.lW tab.lNw h.wNw hl hW
        · exact apartNot tab.hW tab.hNw h.wNw hh hW
        · exact apartNot tab.mW tab.mNw h.wNw hmt hW
      · by_cases hn0 : DispatchKit.nOf st1.data = 0
        · obtain ⟨-, hp'⟩ := ho
          rw [hn0] at hp'
          unfold InRange at hp'
          omega
        · have := gNone h6.gB (hout 0 _ p ho (by omega)).1
          rw [this] at hmp
          exact absurd hmp (by decide)
    · obtain ⟨hG, -, -⟩ := hout s e p ho hs
      refine ⟨⟨Nat.le_refl _, ?_⟩, hGD.oRo p hG⟩
      show InRange (word st1.data.dmem (DispatchKit.dataOf st1.data) + _) _ p
      rw [hGD.clo, hGD.nn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      exact hG
    · obtain ⟨-, a1, a2⟩ := hout s1 e1 p ho1 h1
      obtain ⟨-, b1, b2⟩ := hout s2 e2 p ho2 h2
      omega
  refine DispatchKit.dispatch_step hd gpF cf1 hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => .done _ ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (l6_off p hp) hj
    rcases hx with ho | hw
    · by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        rw [hn0] at hp'
        unfold InRange at hp'
        omega
      · rw [gNone h6.gB (hout 0 _ _ ho (by omega)).1] at hs
        exact absurd hs (by decide)
    · exact wFr p.1 j (l6_off p hp).1 (l6_off p hp).2 hj hw
  -- Back at block 7.
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hX2 : ∀ a, (DispatchKit.Family.out gpF st1.data 0 (DispatchKit.nOf st1.data) a ∨
      DispatchKit.Win D gpF st1.data a) → InRange (W D m) (wN D) a ∨ InRange base size a ∨ m.dmem.get? a = none := by
    intro a ha
    rcases ha with ho | hw
    · by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        rw [hn0] at hp'
        unfold InRange at hp'
        omega
      · exact .inr (.inr (gNone h6.gB (hout 0 _ _ ho (by omega)).1))
    · exact .inl (wWin a hw)
  have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hfr2 fun i hi hx => by
    rcases hx with ho | hw
    · by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        rw [hn0] at hp'
        unfold InRange at hp'
        omega
      · have hG := (hout 0 _ _ ho (by omega)).1
        have hn : 8 * gpn m ≠ 0 := by rw [hGD.nn] at hn0; omega
        obtain ⟨-, -, -, gnw, gg, -⟩ := h6.gB.2 hn
        exact not_inRange_of_apart gg.symm base_nw gnw hi hG
    · exact not_inRange_of_apart ((h.wG.mono (by omega) (Nat.le_refl _)).symm) base_nw (h.wNw.mono (by omega)) hi
        (wWin _ hw)
  have kp2 : Keep D m st2.data.dmem :=
    ⟨(kp1.fr.trans hfr2).mono fun a ha => ha.elim id (hX2 a), fun q hq => (hl2 q).trans (kp1.lv q hq)⟩
  have hw2 : ∀ p ∈ L6 m G, word st2.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := hcf2.words
  refine ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs .rbx rfl).trans ((keepR' hm1 g_k (by simp)).trans h6.rbx), (hcs .rbp rfl).trans (hm1.regs .rbp _ g_bp),
    (hcs .r13 rfl).trans ((keepR' hm1 g_k (by simp)).trans h6.r13),
    (hcs .r14 rfl).trans ((keepR' hm1 g_k (by simp)).trans h6.r14),
    (hcs .r15 rfl).trans ((keepR' hm1 g_k (by simp)).trans h6.r15),
    ⟨fun p hp => hw2 p (by simp only [L6, List.mem_append]; exact .inl (.inl hp)), hcf2.df, hcf2.kept⟩,
    fun p hp => ?_, h6.gB.keep (fun _ => (hl2 G).trans (hl1 G)) (hk01.trans hsv2.2.1), fun i hi => ?_, kp2,
    fun q hq => h6.lv q (by rwa [hl2 q, hl1 q] at hq)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact hw2 _ (by simp [L6])
  · rw [gpJoin hGD hj i hi]
    exact gpowSame h tab kp1 (Nat.mod_lt _ (by decide))

end

end

end X86.Pilot.LayoutBuild
