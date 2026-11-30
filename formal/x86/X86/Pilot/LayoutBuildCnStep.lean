module

public import X86.Pilot.LayoutBuildCnMain

/-!
# `cpu::layout::build`: the bytecode counters' dispatch (`CountsOk`)

`wC0` from `At708` to `dispatch(len, New_call_11, &closure)` (the closure at frame 264, the captures at 432), what
the dispatch entry knows (`CnD`), `dispatch`'s contract over `cnF`, and on the join column 3 written: `At127`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.LayoutBuildCnWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- Window 3's slots as an interval of addresses. -/
theorem cnOut_iff {D : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {d : MachineData}
    (h : Pre D TP m) (hb : BodyF D V m B d) {s e : Nat} (hse : s < e) (he : e ≤ wl m 3)
    {p : BitVec 64} :
    cnOut m B s e p ↔ (wptr m B 3).toNat + 8 * s ≤ p.toNat ∧ p.toNat < (wptr m B 3).toNat + 8 * e := by
  have qs := h.ck.qSz
  have hw3 := win_in_q h (c := 3) (by rw [h.ck.nc]; decide) (win3 m)
  rw [← wl3] at hw3
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have qnw := (qO.2 (by omega)).2.2.2.1
  unfold NoWrap at qnw
  have e0 : (wptr m B 3).toNat = B.Q.toNat + 8 * wpos0 (nv m) (ncol m) 3 := by
    rw [wptr3, toNat_add_ofNat _ _ (by omega)]
  unfold cnOut
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The bytecode counters' dispatch** (708 to 722), `dispatch`'s and `New_call_11`'s contracts, `CnTab` from
`TP`. -/
theorem countsOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hd : DispatchKit.DispatchSpec D)
    (h11 : Spec (Labels.label X86.Code.F.New_call_11.sym) FillCounts.Pre FillCounts.Post)
    (htp : ∀ m, TP m → CnTab D m) : CountsOk D TP V k := by
  intro m B st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  have hT := htp m h.tp
  have nc := h.ck.nc
  have hbl : bcL m < 2 ^ 64 := by unfold bcL; exact BitVec.isLt _
  have hlen := hT.len
  have wO : Own m st.data.dmem B.Wp (16 * ncol m) := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have n16 : 16 * ncol m ≠ 0 := by rw [nc]; decide
  obtain ⟨-, -, wm, wnw, -, wf⟩ := wO.2 n16
  have wAp : Apart B.Wp (16 * ncol m) (B0 m) 760 := fApart wf wnw b0m (by omega) (by decide)
  have w64 : 64 ≤ 16 * ncol m := by rw [nc]; decide
  let E := Env.ofMachine st.data [(B0 m, 760), (B.Wp, 64)] (fun _ => 0) (Host.addrOf (k + 722)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, ⟨wm.mono w64, wnw.mono w64⟩, trivial⟩
    (show List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) [(B0 m, 760), (B.Wp, 64)] by
      simp [(wAp.mono w64 (Nat.le_refl _)).symm])
  have ld0 : ∀ o w, (o, w) ∈ fws m B → o ≤ 744 → E.load 0 (o + 8) 8 = w := fun o w hw ho => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.fw (o, w) hw
  have l64 : E.load 0 64 8 = B.Wp := ld0 56 _ (by simp [fws]) (by decide)
  have l216 : E.load 0 216 8 = execP m + 56#64 := ld0 208 _ (by simp [fws]) (by decide)
  have l56 : E.load 1 56 8 = BitVec.ofNat 64 (wl m 3) := by
    rw [load_eq (r := 1) rfl (wm.mono w64) (by decide)]
    exact (hb.wins 3 (by rw [nc]; decide)).1
  have l48 : E.load 1 48 8 = word st.data.dmem (B.Wp + BitVec.ofNat 64 48) :=
    load_eq (r := 1) rfl (wm.mono w64) (by decide)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have pt : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval E = F m + BitVec.ofNat 64 o :=
    fun o => (eval_ptr rfl (o + 8)).trans (f_b0 m o).symm
  have hm : Match E SC st.data := by
    have h0 : Match E (init [760, 64] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 272), (.r12, .lit 1), (.r13, .ptr 0 440),
        (.r14, .ptr 0 376)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, hA.rbx.trans (pt 264).symm, hA.r12,
        hA.r13.trans (pt 432).symm, hA.r14.trans (pt 368).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 64 8) (r := 1) (o := 0) (by
      rw [show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, l64, Env.base_eq (b := B.Wp) (n := 64) rfl]
      simp)
  ok_split wC0_ok with a_sp a_dx a_di a_si a_12 a_15 a_ret a272 a280 a288 a296 a304 a440 a448 a_ww a_rg
  walk_open hp wC0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrg : wC0.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ fws m B) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws]) (by decide)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wC0.S0.mem 0 (o + 8) 8).eval E := fun o ho => fword hm1 hwf rfl hrg ho
  -- `BodyF` and the columns through the walk.
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hpcB := hb.pc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega))
  -- What the dispatch entry knows.
  have hnn : nOf st1.data = wl m 3 := by
    unfold DispatchKit.nOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    show (E.load 1 56 8).toNat = _
    rw [l56, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hD : CnD D V m B st1.data := by
    refine ⟨hsp1, (hm1.regs .rdx _ a_dx).trans (pt 264), hnn, ?_, fun p hp => ?_, fun hn => ?_, bd1, hT⟩
    · unfold DispatchKit.callOf
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
      have hz := hT.lab
      have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_11.sym)).eval E =
          (Labels.label X86.Code.F.New_call_11.sym).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_11.sym).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
    · rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ hp)
      simp only [LCn, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wd 264 (by decide), a272]; exact pt 432
      · rw [wd 280 (by decide), a288]; rfl
      · rw [wd 288 (by decide), a296]; exact l56
      · rw [wd 296 (by decide), a304]; exact l56
      · rw [wd 432 (by decide), a440]; exact pt 368
      · rw [wd 440 (by decide), a448]; exact l216
    · rw [wd 272 (by decide), a280]
      show E.load 1 48 8 = _
      rw [l48]
      exact (hb.wins 3 (by rw [nc]; decide)).2 hn
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 16) (by decide)
  have hoq : ∀ s e p, e ≤ nOf st1.data → cnOut m B s e p →
      InRange B.Q (8 * qn m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (st1.data.dmem.get? p).isSome :=
    fun s e p he ho => cn_q h bd1 (by rw [← hnn]; exact he) ho
  have hPre : DispatchKit.Pre D (cnF D m B) st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (hb.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, cnTasks h11 h hD⟩
    · rcases hx with hr | ho
      · exact hr.2.1 hp
      · have := (wIn p hp).2.1
        rw [(hoq 0 _ p (Nat.le_refl _) ho).2.1] at this
        exact absurd this (by decide)
    · rw [hnn] at he
      have h0 : 0 < wl m 3 := by omega
      have hs' := (cnOut_iff h bd1 hs he).mp ho
      have ho' : cnOut m B 0 (nOf st1.data) p := by
        rw [hnn]
        exact (cnOut_iff h bd1 h0 (Nat.le_refl _)).mpr ⟨by omega, by omega⟩
      exact ⟨ho', fun hr => hr.2.2.2 (by rw [← hnn]; exact ho')⟩
    · rw [hnn] at he
      have h0 : 0 < wl m 3 := by omega
      have a1 := (cnOut_iff h bd1 h1 (by omega)).mp ho1
      have a2 := (cnOut_iff h bd1 h2 he).mp ho2
      omega
  have offs : ∀ p ∈ ws m ++ fws m B, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    · exact fwsLT_off (t := 0) (Pd := 0) (pcap := 0) p (List.mem_append_left _ hp)
  refine DispatchKit.dispatch_step hd (cnF D m B) cf1 hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (offs p hp) hj
    rcases hx with ho | hw
    · rw [(hoq 0 _ _ (Nat.le_refl _) ho).2.1] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
  -- Back at 722.
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hwin : ∀ p, DispatchKit.Win D (cnF D m B) st1.data p → (m.dmem.get? p).isSome :=
    fun p hw => (wIn p (inMono hw (by show D + 16 ≤ D + 16 + 8; omega))).2.1
  have hX2 : QPX m B st1.data.dmem
      (fun p => (cnF D m B).out st1.data 0 (nOf st1.data) p ∨ DispatchKit.Win D (cnF D m B) st1.data p) :=
    fun a ha => by
      rcases ha with ho | hw
      · exact .inr (.inr (.inr (.inl (hoq 0 _ a (Nat.le_refl _) ho).1)))
      · exact .inl (hwin a hw)
  have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hfr2 fun i hi hx => by
    rcases hx with ho | hw
    · exact (hoq 0 _ _ (Nat.le_refl _) ho).2.2.1 (inRange_self base_nw hi)
    · have hg := h.wG
      exact apX hg h.wNw base_nw (wIn _ (inMono hw (by show D + 16 ≤ D + 16 + 8; omega))).1 (inRange_self base_nw hi)
  have kp2 : Keep D m st2.data.dmem := ⟨(bd1.kp.fr.trans hfr2).mono fun a ha => ha.elim id fun hx => by
      rcases hx with ho | hw
      · exact .inr (.inr (hoq 0 _ a (Nat.le_refl _) ho).2.1)
      · exact .inl (wWin a hw), fun q hq => (hl2 q).trans (bd1.kp.lv q hq)⟩
  have bd2 := BodyF.keepQ h bd1 ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩
    hsv2.2.1 hfr2 hX2 (fun b _ _ => hl2 _) kp2
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN), (hcs .r12 rfl).trans (hm1.regs .r12 _ a_12),
    (hcs .r15 rfl).trans ((hm1.regs .r15 _ a_15).trans l64), fun p hp => hcf2.words p (List.mem_append_right _ hp),
    cnCols h hD cols1 hj hfr2 hwin, bd2⟩

end

end

end X86.Pilot.LayoutBuild
