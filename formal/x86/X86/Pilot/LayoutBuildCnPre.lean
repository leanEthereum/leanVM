module

public import X86.Pilot.LayoutBuildCnFam

/-!
# `cpu::layout::build`: the bytecode counters' tasks' precondition

`cn_view`: the closure and the captures in a task's view (the slots, `g_powers`' buffer and count, the counts and
their length, the range); `cn_pre`: `FillCounts.Pre` on every range's entry.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d m1 : MachineData} {B : Bufs}
  {s e : Nat}

/-- The execution's header is an input, as at the entry. -/
theorem cn_hdr (h : Pre D TP m) (hD : CnD D V m B d) (hi : TaskIn (cnF D m B) d s e m1) {j : Nat} (hj : j < 248) :
    m1.dmem.get? (execP m + BitVec.ofNat 64 j) = m.dmem.get? (execP m + BitVec.ofNat 64 j) := by
  have eM : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have eN : NoWrap (execP m) 248 := h.hNw (execP m, 248) (by simp [hdrs])
  have eW : Apart (execP m) 248 (W D m) (wN D + 8) := h.hW (execP m, 248) (by simp [hdrs])
  have eG : Apart (execP m) 248 base size := h.hG (execP m, 248) (by simp [hdrs])
  have hN := nums h
  have hin := inRange_self eN hj
  refine (hi.shared _ (.inl (cn_ro h hD (mapAt eM hin) (.inr fun hx => apX eW eN (h.wNw) hin hx)
    fun hx => apX eG eN base_nw hin hx))).trans ?_
  exact hdrByte h hD.bd.kp (b := (execP m, 248)) (by simp [hdrs]) hj

/-- A byte of the counts is an input, as at the entry. -/
theorem cn_bcB (h : Pre D TP m) (hD : CnD D V m B d) (hi : TaskIn (cnF D m B) d s e m1) {p : BitVec 64}
    (hp : InRange (bcP m) (4 * bcL m) p) : (cnF D m B).ro d p ∧ m1.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hs, hw, hg⟩ := hD.tab.ro p hp
  have hr := cn_ro h hD hs (.inr hw) hg
  refine ⟨hr, (hi.shared p (.inl hr)).trans (hD.bd.kp.fr p fun hx => ?_)⟩
  rcases hx with hx | hx | hx
  · exact hw (inMono hx (by omega))
  · exact hg hx
  · rw [hx] at hs
    exact absurd hs (by decide)

/-- A byte of `g_powers`' buffer is an input. -/
theorem cn_gB (h : Pre D TP m) (hD : CnD D V m B d) {p : BitVec 64} (hp : InRange B.G (8 * gpn m) p) :
    (cnF D m B).ro d p := by
  have hb := hD.bd
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have g0 : 8 * gpn m ≠ 0 := by intro h0; unfold InRange at hp; omega
  obtain ⟨-, -, gm, gnw, gg, -⟩ := gO.2 g0
  obtain ⟨-, -, wIn, -, -⟩ := dwin h hD.rsp hb.cf.kept (S := 16) (by decide)
  refine ⟨mapAt gm hp, fun hx => ?_, fun hx => apX gg gnw base_nw hp hx, fun ho => ?_⟩
  · have := (wIn p hx).2.1
    rw [gO.none hp] at this
    exact absurd this (by decide)
  · obtain ⟨hq, -, -, -⟩ := cn_q h hb (Nat.le_refl _) ho
    have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
    have q0 : 8 * qn m ≠ 0 := by intro h0; unfold InRange at hq; omega
    have gq := disj_idx hb.dj (i := 0) (j := 1) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) g0 q0
    exact apX gq gnw (qO.2 q0).2.2.2.1 hp hq

/-- **The closure and the captures in a task's view.** -/
theorem cn_view (h : Pre D TP m) (hD : CnD D V m B d) (hi : TaskIn (cnF D m B) d s e m1) (hs : s < e)
    (he : e ≤ nOf d) :
    FillCounts.clOf m1 = F m + BitVec.ofNat 64 264 ∧ FillCounts.capsOf m1 = F m + BitVec.ofNat 64 432 ∧
      FillCounts.baseOf m1 = wptr m B 3 ∧ FillCounts.wOf m1 = 1#64 ∧ (FillCounts.lenOf m1).toNat = wl m 3 ∧
      FillCounts.gvOf m1 = F m + BitVec.ofNat 64 368 ∧ FillCounts.trOf m1 = execP m + 56#64 ∧
      FillCounts.bcOf m1 = bcP m ∧ (FillCounts.bcLenOf m1).toNat = bcL m ∧ FillCounts.gpOf m1 = B.G ∧
      (FillCounts.gpLenOf m1).toNat = gpn m ∧ FillCounts.sOf m1 = s ∧ FillCounts.eOf m1 = e ∧
      ∀ t < bcL m, (FillCounts.bcAt m1 t).toNat = bc m t := by
  have fw := hD.fw
  rw [hD.nn] at he
  have hlen := hD.tab.len
  have hbl : bcL m < 2 ^ 64 := by unfold bcL; exact BitVec.isLt _
  have fwd : ∀ o, o + 8 ≤ 744 → word m1.dmem (F m + BitVec.ofNat 64 o) = word d.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by
      rw [addr_add]
      exact hi.shared _ (.inl (cn_roF h hD (by omega)))
  have ewd : ∀ o, o + 8 ≤ 248 → word m1.dmem (execP m + BitVec.ofNat 64 o) = ew m o := fun o ho =>
    word_congr fun j hj => by rw [addr_add]; exact cn_hdr h hD hi (by omega)
  have hcl : FillCounts.clOf m1 = F m + BitVec.ofNat 64 264 := hi.data.trans hD.data
  have hcaps : FillCounts.capsOf m1 = F m + BitVec.ofNat 64 432 := by
    unfold FillCounts.capsOf
    rw [hcl, fwd 264 (by decide)]
    exact fw (264, _) (by simp [LCn])
  have hgv : FillCounts.gvOf m1 = F m + BitVec.ofNat 64 368 := by
    unfold FillCounts.gvOf
    rw [hcaps, fwd 432 (by decide)]
    exact fw (432, _) (by simp [LCn])
  have htr : FillCounts.trOf m1 = execP m + 56#64 := by
    unfold FillCounts.trOf
    rw [hcaps, addr_add, fwd 440 (by decide)]
    exact fw (440, _) (by simp [LCn])
  have hbc : FillCounts.bcOf m1 = bcP m := by
    unfold FillCounts.bcOf
    rw [htr, addr_add]
    exact ewd 208 (by decide)
  refine ⟨hcl, hcaps, ?_, ?_, ?_, hgv, htr, hbc, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · unfold FillCounts.baseOf
    rw [hcl, addr_add, fwd 272 (by decide)]
    exact hD.c272 (by omega)
  · unfold FillCounts.wOf
    rw [hcl, addr_add, fwd 280 (by decide)]
    exact fw (280, _) (by simp [LCn])
  · unfold FillCounts.lenOf
    rw [hcl, addr_add, fwd 288 (by decide), fw (288, BitVec.ofNat 64 (wl m 3)) (by simp [LCn]), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold FillCounts.bcLenOf
    rw [htr, addr_add]
    exact congrArg BitVec.toNat (ewd 216 (by decide))
  · unfold FillCounts.gpOf
    rw [hgv, addr_add, fwd 376 (by decide)]
    exact fw (376, _) (by simp [fws])
  · unfold FillCounts.gpLenOf
    rw [hgv, addr_add, fwd 384 (by decide), fw (384, BitVec.ofNat 64 (gpn m)) (by simp [fws]), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.ck.gp (by decide))
  · unfold FillCounts.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)
  · unfold FillCounts.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega)
  · unfold FillCounts.bcAt bc
    rw [hbc]
    congr 1
    exact wordN_congr fun j hj => by
      rw [addr_add]
      exact (cn_bcB h hD hi (inRange_self hD.tab.nw (by omega))).2

/-- **The task's precondition at every range's entry.** -/
theorem cn_pre (h : Pre D TP m) (hD : CnD D V m B d) (hi : TaskIn (cnF D m B) d s e m1) (hs : s < e)
    (he : e ≤ nOf d) : FillCounts.Pre m1 := by
  obtain ⟨hcl, hcaps, hbase, hw1, hlen, hgv, htr, hbc, hbl, hgp, hgl, hsO, heO, hbcAt⟩ := cn_view h hD hi hs he
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hb := hD.bd
  have hT := hD.tab
  have he' := he
  rw [hD.nn] at he'
  have hbL : e ≤ bcL m := Nat.le_trans he' hT.len
  have hgpn : 0 < gpn m := Nat.lt_of_le_of_lt (Nat.zero_le _) (hT.idx s (by omega))
  have hst := hi.stack
  have knw := stack_nw hst
  obtain ⟨klo, -, kmap⟩ := hst
  have hf := hN.f
  have top := hN.top
  -- The regions.
  have frN : ∀ o n, o + n ≤ 744 → NoWrap (F m + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have frB : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p →
      ∃ j < 744, p = F m + BitVec.ofNat 64 j := fun o n hon p hp => by
    obtain ⟨i, hi', rfl⟩ := lbOff hp
    exact ⟨o + i, by omega, addr_add _ _ _⟩
  have frRo : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p → (cnF D m B).ro d p :=
    fun o n hon p hp => by
      obtain ⟨j, hj, rfl⟩ := frB o n hon p hp
      exact cn_roF h hD hj
  have frIn : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p →
      InRange (B0 m) 752 p := fun o n hon p hp => by
    obtain ⟨j, hj, rfl⟩ := frB o n hon p hp
    rw [f_b0]
    exact inRange_self (b0n.mono (by decide)) (by omega)
  have frD : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p → (m.dmem.get? p).isSome :=
    fun o n hon p hp => mapAt (b0m.mono (by decide)) (frIn o n hon p hp)
  have frW : ∀ o n, o + n ≤ 744 → ∀ p, InRange (F m + BitVec.ofNat 64 o) n p → InRange (W D m) (wN D + 8) p :=
    fun o n hon p hp => inMono (b0W h (frIn o n hon p hp)) (by omega)
  have eM : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have eN : NoWrap (execP m) 248 := h.hNw (execP m, 248) (by simp [hdrs])
  have eW : Apart (execP m) 248 (W D m) (wN D + 8) := h.hW (execP m, 248) (by simp [hdrs])
  have eG : Apart (execP m) 248 base size := h.hG (execP m, 248) (by simp [hdrs])
  have tN : NoWrap (execP m + 56#64) 168 := eN.shift (o := 56) (by decide) (by decide)
  have tIn : ∀ p, InRange (execP m + 56#64) 168 p → InRange (execP m) 248 p := fun p hp =>
    inSub (o := 56) eN (by decide) hp
  have tD : ∀ p, InRange (execP m + 56#64) 168 p → (m.dmem.get? p).isSome := fun p hp => mapAt eM (tIn p hp)
  have tW : ∀ p, InRange (execP m + 56#64) 168 p → ¬InRange (W D m) (wN D + 8) p := fun p hp hx =>
    apX eW eN h.wNw (tIn p hp) hx
  have tRo : ∀ p, InRange (execP m + 56#64) 168 p → (cnF D m B).ro d p := fun p hp =>
    cn_ro h hD (tD p hp) (.inr (tW p hp)) fun hx => apX eG eN base_nw (tIn p hp) hx
  have bD : ∀ p, InRange (bcP m) (4 * bcL m) p → (m.dmem.get? p).isSome := fun p hp => (hT.ro p hp).1
  have bW : ∀ p, InRange (bcP m) (4 * bcL m) p → ¬InRange (W D m) (wN D + 8) p := fun p hp => (hT.ro p hp).2.1
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have g0 : 8 * gpn m ≠ 0 := by omega
  obtain ⟨-, -, -, gnw, -, -⟩ := gO.2 g0
  have gF : ∀ p, InRange B.G (8 * gpn m) p → m.dmem.get? p = none := fun p hp => gO.none hp
  have oF : ∀ p, cnOut m B s e p → m.dmem.get? p = none := fun p hp => (cn_q h hb he' hp).2.1
  have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have qs := h.ck.qSz
  have hw3 := win_in_q h (c := 3) (by rw [h.ck.nc]; decide) (win3 m)
  rw [← wl3] at hw3
  have q0 : 8 * qn m ≠ 0 := by omega
  obtain ⟨-, -, -, qnw, -, -⟩ := qO.2 q0
  have oN : NoWrap (wptr m B 3 + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) := by
    rw [wptr3, addr_add]
    exact qnw.shift (by omega) (by omega)
  have roM : ∀ a n, NoWrap a n → (∀ p, InRange a n p → (cnF D m B).ro d p) → Mapped m1.dmem a n :=
    fun a n hn hr i hi' => by
      have hr' := hr _ (inRange_self hn hi')
      rw [hi.shared _ (.inl hr')]
      exact hr'.1
  -- Apart, three ways.
  have apK : ∀ a n, 0 < n → (∀ p, InRange a n p → (cnF D m B).ro d p ∨ cnOut m B s e p) →
      Apart (FillCounts.Fk m1) 24 a n := fun a n hn hX =>
    apart_of_notIn (by decide) hn fun p hk hx => hi.apart p hk (hX p hx)
  have apDF : ∀ {a b : BitVec 64} {n k : Nat}, 0 < n → 0 < k →
      (∀ p, InRange a n p → (m.dmem.get? p).isSome) →
      (∀ p, InRange b k p → m.dmem.get? p = none) → Apart a n b k := fun hn hk hA hB =>
    apart_of_notIn hn hk fun p ha hb' => by
      have := hA p ha
      rw [hB p hb'] at this
      exact absurd this (by decide)
  have apWX : ∀ {a b : BitVec 64} {n k : Nat}, 0 < n → 0 < k →
      (∀ p, InRange a n p → InRange (W D m) (wN D + 8) p) →
      (∀ p, InRange b k p → ¬InRange (W D m) (wN D + 8) p) → Apart a n b k := fun hn hk hA hB =>
    apart_of_notIn hn hk fun p ha hb' => hB p hb' (hA p ha)
  have fr2 : ∀ o o' n n', o + n ≤ o' → o' + n' ≤ 744 →
      Apart (F m + BitVec.ofNat 64 o) n (F m + BitVec.ofNat 64 o') n' := fun o o' n n' h1 h2 => by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have oR : ∀ p, cnOut m B s e p → cnOut m B s e p := fun _ h => h
  have hbl0 : 0 < 4 * bcL m := by omega
  have hes : 0 < 8 * (e - s) := by omega
  have hout : FillCounts.outOf m1 = wptr m B 3 + BitVec.ofNat 64 (8 * s) := by
    unfold FillCounts.outOf
    rw [hbase, hsO]
  refine ⟨hw1, by rw [heO, hlen]; exact he', by rw [heO, hbl]; exact hbL, fun t h1 h2 => ?_, klo, kmap, knw,
    by rw [hcl]; exact roM _ _ (frN 264 32 (by decide)) (frRo 264 32 (by decide)),
    by rw [hcl]; exact frN 264 32 (by decide),
    by rw [hcaps]; exact roM _ _ (frN 432 16 (by decide)) (frRo 432 16 (by decide)),
    by rw [hcaps]; exact frN 432 16 (by decide), by rw [htr]; exact roM _ _ tN tRo, by rw [htr]; exact tN,
    by rw [hgv]; exact roM _ _ (frN 368 24 (by decide)) (frRo 368 24 (by decide)),
    by rw [hgv]; exact frN 368 24 (by decide),
    by rw [hbc, hbl]; exact roM _ _ hT.nw fun p hp => (cn_bcB h hD hi hp).1, by rw [hbc, hbl]; exact hT.nw,
    by rw [hgp, hgl]; exact roM _ _ gnw fun p hp => cn_gB h hD hp, by rw [hgp, hgl]; exact gnw, ?_,
    by rw [hout, heO, hsO]; exact oN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsO] at h1
    rw [heO] at h2
    rw [hbcAt t (by omega), hgl]
    exact hT.idx t (by omega)
  · rw [hout, heO, hsO]
    intro i hi'
    have hp : cnOut m B s e (wptr m B 3 + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 i) := inRange_self oN hi'
    rw [hi.shared _ (.inr hp)]
    exact (cn_q h hb he' hp).2.2.2
  · rw [hcl]; exact apK _ _ (by decide) fun p hp => .inl (frRo 264 32 (by decide) p hp)
  · rw [hcaps]; exact apK _ _ (by decide) fun p hp => .inl (frRo 432 16 (by decide) p hp)
  · rw [htr]; exact apK _ _ (by decide) fun p hp => .inl (tRo p hp)
  · rw [hgv]; exact apK _ _ (by decide) fun p hp => .inl (frRo 368 24 (by decide) p hp)
  · rw [hbc, hbl]; exact apK _ _ hbl0 fun p hp => .inl (cn_bcB h hD hi hp).1
  · rw [hgp, hgl]; exact apK _ _ (by omega) fun p hp => .inl (cn_gB h hD hp)
  · rw [hout, heO, hsO]; exact apK _ _ hes fun p hp => .inr hp
  · rw [hcl, hcaps]; exact fr2 264 432 32 16 (by decide) (by decide)
  · rw [hcl, htr]; exact apWX (by decide) (by decide) (frW 264 32 (by decide)) tW
  · rw [hcaps, htr]; exact apWX (by decide) (by decide) (frW 432 16 (by decide)) tW
  · rw [htr, hgv]; exact (apWX (by decide) (by decide) (frW 368 24 (by decide)) tW).symm
  · rw [htr, hbc, hbl]
    exact apart_of_notIn (by decide) hbl0 fun p ht hb' => apX hT.hE eN hT.nw (tIn p ht) hb'
  · rw [htr, hgp, hgl]; exact apDF (by decide) (by omega) tD gF
  · rw [htr, hout, heO, hsO]; exact apDF (by decide) hes tD oF
  · rw [hgv, hbc, hbl]; exact apWX (by decide) hbl0 (frW 368 24 (by decide)) bW
  · rw [hgv, hgp, hgl]; exact apDF (by decide) (by omega) (frD 368 24 (by decide)) gF
  · rw [hgv, hout, heO, hsO]; exact apDF (by decide) hes (frD 368 24 (by decide)) oF
  · rw [hbc, hbl, hgp, hgl]; exact apDF hbl0 (by omega) bD gF
  · rw [hbc, hbl, hout, heO, hsO]; exact apDF hbl0 hes bD oF
  · rw [hgp, hgl, hout, heO, hsO]
    have gq := disj_idx hb.dj (i := 0) (j := 1) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) g0 q0
    exact apart_of_notIn (by omega) hes fun p hg ho => apX gq gnw qnw hg (cn_q h hb he' ho).1

end

end

end X86.Pilot.LayoutBuild
