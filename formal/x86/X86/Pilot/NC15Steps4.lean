module

public import X86.Pilot.NC15Steps3

/-!
# `combine_rows`' fold block task: the vector's allocation

From a block's head through `from_elem(width)` (`hstep`): the vector at 88 a fresh block of zeroed slots, apart from
the done slots' blocks.
-/

namespace X86.Pilot.NC15Steps4

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Alloc X86.AllocModel X86.Pilot.RustAllocKit

@[expose] public section

variable [AllocModel]

/-- A fresh nonempty block is apart from data memory. -/
theorem fresh_ap {d d' : DataMem} {p a : BitVec 64} {n k : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hm : Mapped d a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k := by
  have hp := hF.1
  unfold NoWrap at hp ha
  unfold Apart
  rcases Nat.lt_or_ge (p.toNat + n) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) (p.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · refine RustAlloc.not_fresh hF (hm (p.toNat - a.toNat) (by omega)) ?_
    rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine RustAlloc.not_fresh hF (hm 0 (by omega)) ?_
    rw [inRange_iff hF.1, BitVec.add_zero]
    omega

/-- The call's frame: the vector, bytes not data memory, the registry, the callee's window. -/
def XF (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (G m + BitVec.ofNat 64 88) 24 q ∨ d.get? q = none ∨ InRange base size q ∨ InRange (T m) (stack + 80) q

theorem xf_T {m : MachineData} (hpre : Pre m) {d : DataMem} {q : BitVec 64} (h : XF m d q) :
    InRange (T m) (stack + 304) q ∨ InRange base size q ∨ d.get? q = none := by
  obtain ⟨_, g2, _, g4⟩ := gp hpre
  rcases h with h | h | h | h
  · refine .inl ?_
    rw [inRange_iff (show (G m + BitVec.ofNat 64 88).toNat + 24 ≤ 2 ^ 64 by rw [gk hpre (by decide)]; omega),
      gk hpre (by decide)] at h
    rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)]
    omega
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl (h.mono (by omega))

/-- A byte of a fresh block was not data memory. -/
theorem none_of_fresh {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n q) :
    d.get? q = none := by
  have hn := hF.1
  unfold NoWrap at hn
  rw [inRange_iff hn] at h
  have := hF.2.1 (q.toNat - p.toNat) (by omega)
  rwa [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- The frame's words miss the call's frame. -/
theorem ws_notXF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    ∀ p ∈ ws m, ∀ j < 8, ¬XF m d (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj h
  obtain ⟨_, g2, _, g4⟩ := gp hpre
  obtain ⟨hmG, -⟩ := mapG hpre hk
  have h8 := ws_le p hp
  have h16 : 16 ≤ p.1 ∧ (p.1 + 8 ≤ 88 ∨ 112 ≤ p.1) := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [add_off] at h
  have hq := gk hpre (o := p.1 + j) (by omega)
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at b0
  simp only [← Nat.add_assoc] at kG
  rcases h with h | h | h | h
  · rw [inRange_iff (show (G m + BitVec.ofNat 64 88).toNat + 24 ≤ 2 ^ 64 by rw [gk hpre (by decide)]; omega),
      gk hpre (by decide), hq] at h
    omega
  · have := hmG (p.1 + j) (by omega)
    rw [h] at this
    exact absurd this (by decide)
  · rw [inRange_iff b0, hq] at h
    omega
  · rw [inRange_iff (show (T m).toNat + (stack + 80) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega), hq] at h
    omega

/-- The registry at the entry's data memory, through `from_elem`: its block was not data memory. -/
theorem live_fe {m : MachineData} {d d' : DataMem} (hk : Kept m.dmem d) {p : BitVec 64} {n : Nat} {A B C D : Prop}
    (hz : n = 0 → A ∧ Same d d') (hnz : n ≠ 0 → B ∧ C ∧ Fresh d d' p (32 * n) ∧ D ∧ Adds d d' p (32 * n)) :
    ∀ q, (m.dmem.get? q).isSome → live d' q = live d q := fun q hq => by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact (hz h0).2 q
  · obtain ⟨-, -, hF, -, hadd⟩ := hnz (by omega)
    refine hadd.2 _ fun he => ?_
    subst he
    have h1 := hk _ hq
    have h2 := hF.2.1 0 (by omega)
    rw [BitVec.add_zero] at h2
    rw [h2] at h1
    exact absurd h1 (by decide)

variable [XHostV]

/-- **A block's head**: `from_elem(width)`, the vector at 88 a fresh block of zeroed slots. -/
theorem hstep {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemZ.Pre FromElemZ.Post)
    {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState) (hH : H25 k m b st) :
    Eventually (stepX) (fun st' => ∃ p, A31 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hH.lt
  have hB := hH.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hm0 := ro_map hB hpre.c0
  have hma := ro_map hB hpre.a0
  have a1 := ro_apartG hpre hpre.c0
  have a2 := ro_apartG hpre hpre.a0
  have a3 := hpre.c0a
  let E := Env.ofMachine st.data [(G m, 240), (cw m 0, 8), (wAP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hm0, hpre.c0.nw⟩, ⟨hma, hpre.a0.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S25 st.data := by
    have h0 : Match E (init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rg.r13.trans (eval_ptr rfl 160).symm,
        hH.rg.r14.trans (eval_ptr rfl 112).symm, hH.rg.r15.trans (eval_ptr rfl 128).symm,
        hH.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := cw m 0) (n := 8) rfl, show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 48) (v := cw m 0) (by simp [ws])]
      simp
    · rw [Env.base_eq (b := wAP m) (n := 8) rfl, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
        load_eq (r := 1) rfl hm0 (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.c0 (by decide)]
      simp
      rfl
  ok_split w25_0 with hkp hpt hrg hww hrr
  refine walk_then hp w25 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hH.ge hH.lt hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 88 :=
    (hm1.regs .rdi _ (regs_of hrg (s := .ptr 0 88) (by simp))).trans (eval_ptr rfl 88)
  have hsi1 : st1.data.regs.get64 .rsi = wAW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hma (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.a0 (by decide)]
    rfl
  have hsi1' : reg st1.data .rsi = wAW m := hsi1
  have hdi1' : reg st1.data .rdi = G m + BitVec.ofNat 64 88 := hdi1
  have hkm1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  have hwr : WR 48 st1.data = T m := by
    unfold WR
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide)]
    omega
  have k0 := hpre.kNw
  have kG := hpre.kG
  unfold NoWrap at k0
  have hP : FromElemZ.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, gk hpre (by decide)]; omega, ?_, ?_, ?_, hB1.cf.df.trans hpre.df⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwr]; exact (hpre.kMap.mono (by omega)).of_kept hkm1
    · rw [hwr]; exact hpre.kNw.mono (by omega)
    · rw [hwr]; exact kG.mono (by omega) (Nat.le_refl _)
    · unfold FromElemZ.nOf; rw [hsi1']; exact hpre.n32
    · unfold FromElemZ.outOf; rw [hdi1']; exact (hmG.shift (by decide)).of_kept hk1
    · unfold FromElemZ.outOf; rw [hdi1']; exact hnG.shift (by decide) (by decide)
    · unfold FromElemZ.outOf; rw [hdi1', hwr]
      unfold Apart
      rw [gk hpre (by decide)]
      simp only [← Nat.add_assoc]
      omega
    · unfold FromElemZ.outOf; rw [hdi1']
      have := hpre.kG
      unfold Apart at this ⊢
      simp only [← Nat.add_assoc] at this
      rw [gk hpre (by decide)]
      omega
  have hn : FromElemZ.nOf st1.data = wA m := by unfold FromElemZ.nOf; rw [hsi1']; rfl
  have hout : FromElemZ.outOf st1.data = G m + BitVec.ofNat 64 88 := hdi1'
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 160 :=
    (hm1.regs .r13 _ (regs_of hpt (s := .ptr 0 160) (by simp [ptrs]))).trans (eval_ptr rfl 160)
  have h14 : st1.data.regs.get64 .r14 = G m + BitVec.ofNat 64 112 :=
    (hm1.regs .r14 _ (regs_of hpt (s := .ptr 0 112) (by simp [ptrs]))).trans (eval_ptr rfl 112)
  have h15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 128 :=
    (hm1.regs .r15 _ (regs_of hpt (s := .ptr 0 128) (by simp [ptrs]))).trans (eval_ptr rfl 128)
  have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 b :=
    (hm1.regs .rbx _ (kp_of hkp (by simp))).trans hH.rbx
  refine CallFrame.step hB1.cf hpc1 hfe hP (X := XF m st1.data.dmem) (fun d' hq => ⟨hq.2.2.2.2.1.mono fun q h => ?_,
    hq.2.2.2.2.2⟩) (ws_notXF hpre hkm1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · rcases h with h | h | h | h
    · exact .inl (by rwa [hout] at h)
    · rcases Nat.eq_zero_or_pos (FromElemZ.nOf st1.data) with h0 | h0
      · rw [h0] at h; unfold InRange at h; omega
      · exact .inr (.inl (none_of_fresh (hq.2.2.2.1 (by omega)).2.2.1 h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by rwa [hwr] at h)))
  obtain ⟨hcap, hlen, hz, hnz, hfr, hsv⟩ := hq
  rw [hout, hsi1'] at hcap
  rw [hout, add_off, hsi1'] at hlen
  rw [hn] at hz hnz
  have hfX : SameOutside st1.data.dmem st2.data.dmem (XF m st1.data.dmem) := hfr.mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl (by rwa [hout] at h)
    · rcases Nat.eq_zero_or_pos (FromElemZ.nOf st1.data) with h0 | h0
      · rw [h0] at h; unfold InRange at h; omega
      · rw [hn] at h0
        exact .inr (.inl (none_of_fresh (hnz (by omega)).2.2.1 (by rwa [hn] at h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by rwa [hwr] at h)))
  have hbk : FromElemZ.blk st1.data st2.data = word st2.data.dmem (G m + BitVec.ofNat 64 96) := by
    unfold FromElemZ.blk; rw [hout, add_off]
  rw [hbk] at hz hnz
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hkm2 : Kept m.dmem st2.data.dmem := hkm1.trans hk2
  have hWX : ∀ q, XF m st1.data.dmem q → WOk m st1.data.dmem b q := fun q h => by
    rcases xf_T hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  refine ⟨word st2.data.dmem (G m + BitVec.ofNat 64 96), hpc2, hH.ge, hH.lt, ⟨hcf2, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine done_keep hpre hH.ge hH.lt hkm1 hB1.done hfX hWX hk2 fun b' h1 h2 hw => ?_
    obtain ⟨hp0, -, hF, -, hadd⟩ := hnz hw
    refine hadd.2 _ fun he => ?_
    have hBk := (hB1.done.slot b' h1 h2).blk hw
    have h0 := hBk.map 0 (by omega)
    rw [he, hF.2.1 0 (by omega)] at h0
    exact absurd h0 (by decide)
  · refine xt_keep hkm1 hB1.frame hfX fun q h => ?_
    rcases xf_T hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact fun q hq => (live_fe hkm1 hz hnz q hq).trans (hB1.lv q hq)
  · exact ⟨rsp_back hsp1 hsp2, (hcs2 .r13 rfl).trans h13, (hcs2 .r14 rfl).trans h14, (hcs2 .r15 rfl).trans h15⟩
  · exact (hcs2 .rbx rfl).trans hbx1
  · refine ⟨hcap, rfl, hlen, fun h => (hz h).1, fun hw => ?_,
      fun b' h1 h2 hw => ?_⟩
    · obtain ⟨hp0, hal, hF, -, hadd⟩ := hnz hw
      refine ⟨hp0, by simpa [hsi1'] using hal, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hadd.1⟩
      rcases hm : m.dmem.get? (word st2.data.dmem (G m + BitVec.ofNat 64 96) + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hkm1 _ (by rw [hm]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    · obtain ⟨-, -, hF, -, -⟩ := hnz hw
      have hBk := (hB1.done.slot b' h1 h2).blk hw
      rw [show slotP m st2.data.dmem b' = slotP m st1.data.dmem b' from
        out_keep hpre hkm1 h1 h2 hH.lt hfX hWX (o := 8) (by decide)]
      exact (fresh_ap hF (by omega) hBk.map (by omega) hBk.nw).symm
  · intro t ht j hj
    rcases Nat.eq_zero_or_pos (wA m) with h0 | h0
    · omega
    · obtain ⟨-, -, -, hs, -⟩ := hnz (by omega)
      rw [hs t ht j hj]
      rfl

end

end X86.Pilot.NC15Steps4
