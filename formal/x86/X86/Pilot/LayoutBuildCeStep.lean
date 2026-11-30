module

public import X86.Pilot.LayoutBuildCeFam

/-!
# `cpu::layout::build`: the memory columns' dispatch (`CellsOk`, given `CellsTasks`)

`ceJoin`: on the join every word of the three windows below `cells` its column's value; `ceCols`: the columns with
columns 0 to 2 written; `cellsOk`: `wE0` (the `callq` at 707), what the dispatch entry knows (`CeD`), `dispatch`'s
contract over `ceF`, `At708`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.LayoutBuildCnWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

/-- An index between a monotone sequence's ends lies in one of its steps. -/
theorem step_of {f : Nat → Nat} (hf : ∀ i, f i ≤ f (i + 1)) :
    ∀ n x, f 0 ≤ x → x < f n → ∃ i < n, f i ≤ x ∧ x < f (i + 1)
  | 0, x, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
  | n + 1, x, h1, h2 => by
    by_cases hx : x < f n
    · obtain ⟨i, hi, h⟩ := step_of hf n x h1 hx
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, by omega, h2⟩

section
variable [AllocModel] [XHost] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d d' : MachineData} {B : Bufs}

/-- **Every word of the three windows below `cells`** on the join. -/
theorem ceJoin (hD : CeD D V m B d) (hj : Joined (ceF D V m B) d d') :
    ∀ x < cells m, ∀ k < 3, word d'.dmem (wptr m B k + BitVec.ofNat 64 (8 * x)) = cv V m k x := by
  intro x hx
  have hr := hj.each (Res := fun i dd => ∀ x, ceLo m i ≤ x → x < ceLo m (i + 1) → ∀ k < 3,
      word dd (wptr m B k + BitVec.ofNat 64 (8 * x)) = cv V m k x)
    (fun s e m1 m1' _ he _ hout i h1 h2 x hx1 hx2 => hout.1 x
      (Nat.le_trans (ceLo_mono m h1) hx1) (Nat.lt_of_lt_of_le hx2 (ceLo_mono m h2)))
    (fun s e i dd dd' h1 h2 he hag hr x hx1 hx2 k hk => by
      rw [← hr x hx1 hx2 k hk]
      have l1 := ceLo_mono m h1
      have l2 := ceLo_mono m (show i + 1 ≤ e by omega)
      exact word_congr fun j hj => hag _ ⟨k, hk, by
        rw [addr_add]
        exact inOff (by omega) (by omega)⟩)
  have hn : nOf d = nbCe m := hD.nn
  obtain ⟨i, hi, h1, h2⟩ := step_of (f := ceLo m) (fun i => ceLo_mono m (Nat.le_succ i)) (nbCe m) x
    (by rw [ceLo_zero]; omega) (by rw [ceLo_end]; exact hx)
  exact hr i (by rw [hn]; exact hi) x h1 h2

/-- **The columns with the memory columns written**, through the cells' dispatch. -/
theorem ceCols (h : Pre D TP m) (hD : CeD D V m B d) (hj : Joined (ceF D V m B) d d')
    (hf : SameOutside d.dmem d'.dmem (fun p => (ceF D V m B).out d 0 (nOf d) p ∨ DispatchKit.Win D (ceF D V m B) d p))
    (hwin : ∀ p, DispatchKit.Win D (ceF D V m B) d p → (m.dmem.get? p).isSome) :
    ColsP (fun c => c < 3 ∨ DoneB 6 c) V m d'.dmem B := by
  have hb := hD.bd
  have hc := hD.cols
  have nc := h.ck.nc
  have qs := h.ck.qSz
  have hpc := hb.pc
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m d.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hJ := ceJoin hD hj
  have qp : 8 * qn m ≠ 0 → 8 * B.Pc ≠ 0 → Apart B.Q (8 * qn m) B.P (8 * B.Pc) := fun q0 p0 =>
    disj_idx hb.dj (i := 1) (j := 3) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) q0 p0
  -- A word of `q` outside the three windows is kept.
  have hq : ∀ j < qn m, (∀ k < 3, ¬(wpos0 (nv m) (ncol m) k ≤ j ∧ j < wpos0 (nv m) (ncol m) k + cells m)) →
      word d'.dmem (B.Q + BitVec.ofNat 64 (8 * j)) = word d.dmem (B.Q + BitVec.ofNat 64 (8 * j)) := by
    intro j hj hn
    have q0 : 8 * qn m ≠ 0 := by omega
    have qnw := (qO.2 q0).2.2.2.1
    have qnw' := qnw
    unfold NoWrap at qnw'
    refine word_congr fun b hb8 => hf _ fun hx => ?_
    have hp : (B.Q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat = B.Q.toNat + (8 * j + b) := by
      rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    have hinQ : InRange B.Q (8 * qn m) (B.Q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b) := by
      rw [inRange_iff qnw, hp]
      omega
    rcases hx with ho | hw
    · obtain ⟨k, hk, hin⟩ := ho
      rw [hD.nn, ceLo_zero, ceLo_end] at hin
      have h0 : 0 < cells m := by unfold InRange at hin; omega
      have := (ceR_iff h hb hk h0 (Nat.le_refl _)).mp hin
      rw [hp] at this
      exact hn k hk ⟨by omega, by omega⟩
    · have := hwin _ hw
      rw [qO.none hinQ] at this
      exact absurd this (by decide)
  have hv : ∀ x, 8 * x + 8 ≤ 8 * B.Pc →
      word d'.dmem (B.P + BitVec.ofNat 64 (8 * x)) = word d.dmem (B.P + BitVec.ofNat 64 (8 * x)) := by
    intro x hx
    have p0 : 8 * B.Pc ≠ 0 := by omega
    have pnw := (pO.2 p0).2.2.2.1
    refine bufKeep pnw hf (fun a hx hin => ?_) x hx
    rcases hx with ho | hw
    · have hq' := (ce_q h hb (Nat.le_of_eq hD.nn) ho).1
      have q0 : 8 * qn m ≠ 0 := by intro h0; unfold InRange at hq'; omega
      exact apX (qp q0 p0) (qO.2 q0).2.2.2.1 pnw hq' hin
    · have := hwin _ hw
      rw [pO.none hin] at this
      exact absurd this (by decide)
  refine ⟨fun c hc' hd pos n hw i hi => ?_, fun j hj hn' => ?_, fun l hl x hx => ?_⟩
  · by_cases h3 : c < 3
    · obtain ⟨-, -, hn⟩ := ce_win h h3
      rw [winM m (by omega)] at hw
      simp only [Win.q.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [hn] at hi
      have := hJ i hi c h3
      rw [ce_ptr m B h3, addr_add, show 8 * wpos0 (nv m) (ncol m) c + 8 * i = 8 * (wpos0 (nv m) (ncol m) c + i) by
        omega] at this
      exact this
    · have hd' : DoneB 6 c := hd.resolve_left h3
      rw [hq (pos + i) (by have := win_in_q h hc' hw; omega) fun k hk hin => ?_]
      · exact hc.1 c hc' hd' pos n hw i hi
      · obtain ⟨-, -, hn⟩ := ce_win h hk
        have hwk := winM m (k := k) (by omega)
        rw [hn] at hwk
        exact win_disj (nv := nv m) (by rw [nc]; decide) h.ck.k4 hc' (by rw [nc]; exact Nat.lt_trans hk (by decide))
          (fun e => h3 (e ▸ hk)) hw hwk (j := pos + i) ⟨by omega, by omega⟩ hin
  · rw [hq j hj fun k hk hin => ?_]
    · exact hc.2.1 j hj fun c hc' hd pos n hw => hn' c hc' (.inr hd) pos n hw
    · obtain ⟨-, -, hn⟩ := ce_win h hk
      have hwk := winM m (k := k) (by omega)
      rw [hn] at hwk
      exact hn' k (by rw [nc]; exact Nat.lt_trans hk (by decide)) (.inl hk) _ _ hwk hin
  · have e1 : l * steps m + x < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    rw [hv _ (by omega)]
    have := hc.2.2 l hl x hx
    have ne : ¬outCol + l < 3 := by unfold outCol; omega
    exact ⟨fun hd => this.1 (hd.resolve_left ne), fun hd => this.2 fun hd' => hd (.inr hd')⟩

/-- **The cells' dispatch** (707 to 708), `dispatch`'s contract and the cells' tasks' (`CellsTasks`). -/
theorem cellsOk {k : Nat} (hp : Placed code k) (hd : DispatchKit.DispatchSpec D) (hct : CellsTasks D TP V) :
    CellsOk D TP V k := by
  intro m B st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 708)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SE st.data := by match_with using [SE] [hrsp] []
  ok_split wE0_ok with a_sp a_ret a_ww a_rg a_k
  walk_open hp wE0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf8 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 8) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 8) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := hf8.mono fun a ha => inMono ha (by omega)
  have kr : ∀ q ∈ ([.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] :
      List Reg64), reg st1.data q = reg st.data q := fun q hq => keepR' hm1 a_k hq
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LCe m)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws, LCe]; intro x hx; omega) (by decide)
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO : Own m st.data.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m st.data.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have wO : Own m st.data.dmem B.Wp (16 * ncol m) := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have hpcB := hb.pc
  have nc := h.ck.nc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega))
  have hf := hN.f
  have top := hN.top
  have hb0 := hN.b0
  have hD : CeD D V m B st1.data := by
    refine ⟨hsp1, (kr .rdx (by simp)).trans hA.rdx, ?_, ?_, fun p hp => cf1.words p (List.mem_append_right _ hp),
      fun c hc => ?_, cols1, bd1⟩
    · unfold DispatchKit.nOf
      rw [kr .rdi (by simp), hA.rdi, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
    · unfold DispatchKit.callOf
      rw [kr .rsi (by simp), hA.rsi]
      rfl
    · have e1 : word st1.data.dmem (F m + BitVec.ofNat 64 (432 + 32 * c)) =
          word st.data.dmem (F m + BitVec.ofNat 64 (432 + 32 * c)) := hf8.word fun j hj hx => by
        have b0n' := b0n
        unfold NoWrap at b0n'
        rw [addr_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hf, hb0] at hx
        omega
      have e2 := wO.word hf1 hX (i := 2 * c) (by rw [nc, show nCols = 158 from rfl]; omega)
      rw [show 8 * (2 * c) = 16 * c by omega] at e2
      rw [e1, e2]
      exact hA.vp c hc
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 184) (by decide)
  have hoq : ∀ s e p, e ≤ nOf st1.data → ceOut m B s e p →
      InRange B.Q (8 * qn m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (st1.data.dmem.get? p).isSome :=
    fun s e p he ho => ce_q h bd1 (by rw [← hD.nn]; exact he) ho
  have hPre : DispatchKit.Pre D (ceF D V m B) st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (hb.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ce_disj h bd1 hle (by rw [← hD.nn]; exact he) ho1 ho2,
      hct m B st1.data h hD⟩
    · rcases hx with hr | ho
      · exact hr.2.1 hp
      · have := (wIn p hp).2.1
        rw [(hoq 0 _ p (Nat.le_refl _) ho).2.1] at this
        exact absurd this (by decide)
    · rw [hD.nn] at he
      obtain ⟨k, hk, hin⟩ := ho
      have hle := ceLo_mono m he
      rw [ceLo_end] at hle
      have hlt : ceLo m s < ceLo m e := by unfold InRange at hin; omega
      have a := (ceR_iff h bd1 hk hlt hle).mp hin
      have ho' : ceOut m B 0 (nOf st1.data) p := by
        refine ⟨k, hk, ?_⟩
        rw [hD.nn, ceLo_zero, ceLo_end]
        have h0 : 0 < cells m := by omega
        exact (ceR_iff h bd1 hk h0 (Nat.le_refl _)).mpr ⟨by have := Nat.zero_le (ceLo m s); omega, by omega⟩
      exact ⟨ho', fun hr => hr.2.2.2 (by rw [← hD.nn]; exact ho')⟩
  have offs : ∀ p ∈ ws m ++ (fws m B ++ LCe m), 16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    rcases List.mem_append.mp hp with hp | hp
    · exact fwsLT_off (t := 0) (Pd := 0) (pcap := 0) p (List.mem_append_left _ hp)
    · simp only [LCe, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨c, hc, rfl | rfl | rfl⟩ <;>
        simp <;> omega
  refine DispatchKit.dispatch_step hd (ceF D V m B) cf1 hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (offs p hp) hj
    rcases hx with ho | hw
    · rw [(hoq 0 _ _ (Nat.le_refl _) ho).2.1] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hwin : ∀ p, DispatchKit.Win D (ceF D V m B) st1.data p → (m.dmem.get? p).isSome :=
    fun p hw => (wIn p (inMono hw (by show D + 184 ≤ D + 184 + 8; omega))).2.1
  have hX2 : QPX m B st1.data.dmem
      (fun p => (ceF D V m B).out st1.data 0 (nOf st1.data) p ∨ DispatchKit.Win D (ceF D V m B) st1.data p) :=
    fun a ha => by
      rcases ha with ho | hw
      · exact .inr (.inr (.inr (.inl (hoq 0 _ a (Nat.le_refl _) ho).1)))
      · exact .inl (hwin a hw)
  have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hfr2 fun i hi hx => by
    rcases hx with ho | hw
    · exact (hoq 0 _ _ (Nat.le_refl _) ho).2.2.1 (inRange_self base_nw hi)
    · exact apX h.wG h.wNw base_nw (wIn _ (inMono hw (by show D + 184 ≤ D + 184 + 8; omega))).1
        (inRange_self base_nw hi)
  have kp2 : Keep D m st2.data.dmem := ⟨(bd1.kp.fr.trans hfr2).mono fun a ha => ha.elim id fun hx => by
      rcases hx with ho | hw
      · exact .inr (.inr (hoq 0 _ a (Nat.le_refl _) ho).2.1)
      · exact .inl (wWin a hw), fun q hq => (hl2 q).trans (bd1.kp.lv q hq)⟩
  have bd2 := BodyF.keepQ h bd1 ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩
    hsv2.2.1 hfr2 hX2 (fun b _ _ => hl2 _) kp2
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs .rbx rfl).trans ((kr .rbx (by simp)).trans hA.rbx),
    (hcs .r12 rfl).trans ((kr .r12 (by simp)).trans hA.r12), (hcs .r13 rfl).trans ((kr .r13 (by simp)).trans hA.r13),
    (hcs .r14 rfl).trans ((kr .r14 (by simp)).trans hA.r14),
    fun p hp => hcf2.words p (List.mem_append_right _ (List.mem_append_left _ hp)), ceCols h hD hj hfr2 hwin, bd2⟩

end

end

end X86.Pilot.LayoutBuild
