module

public import X86.Pilot.ADLR2

/-!
# `aggregate_deferred_claims`'s low rounds: memory after a low round's `round` (`rd_memL`)

`FrL`: region 0's bytes the walk and `round` may write (the return slot, the transcript, three headers); `round` also
writes `sums`' header, outside region 0. From a cut's `Body` and `Heap` (the four vectors of `hs3`), through a walk
writing the return slot and `round`: `Body`, `Heap`, region 0's bytes outside `FrL` kept.
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- Region 0's bytes a low round writes: the return slot, the transcript, the three headers in the frame. -/
def FrL (m : MachineData) (q : BitVec 64) : Prop :=
  ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
    ((R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728) ∨
    ((R0 m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 88) ∨
    ((R0 m).toNat + 112 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 136) ∨
    ((R0 m).toNat + 240 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264)

/-- **What the walk and `round` may change.** -/
theorem yr_casesL (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m)
    (eS : RoundAD.selfOf d = fa m 488) (eH : RoundAD.hdrs d = hdL m) {q : BitVec 64}
    (h : InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc d q) :
    FrL m q ∨ InRange (sv m) 24 q ∨ InAny ((hdL m).map (blkR d.dmem · 16)) q ∨ InRange base size q ∨
      ((R0 m).toNat - (stack + Kc) ≤ q.toNat ∧ q.toNat < (R0 m).toNat) ∨ d.dmem.get? q = none := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  have e : ∀ o', o' + 24 ≤ 1000 → InRange (fa m o') 24 q →
      (R0 m).toNat + 8 + o' ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 + o' + 24 := fun o' ho' hq => by
    obtain ⟨f0, -, -⟩ := fa_win hpre (o := o') (n := 24) ho'
    rw [inRange_iff (by omega), f0] at hq
    omega
  rcases h with ⟨p, hp, a, b⟩ | h | ⟨r, hr', hin⟩ | h | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at a b
    exact .inl (.inl ⟨by omega, by omega⟩)
  · rw [eS] at h
    obtain ⟨f0, -, -⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
    rw [inRange_iff (by omega), f0] at h
    exact .inl (.inr (.inl ⟨by omega, by omega⟩))
  · rw [eH] at hr'
    simp only [hdL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · have := e 232 (by decide) hin; exact .inl (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
    · have := e 56 (by decide) hin; exact .inl (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    · exact .inr (.inl hin)
    · have := e 104 (by decide) hin; exact .inl (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  · unfold RoundAD.blks at h; rw [eH] at h; exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rw [inRange_iff (by omega), hW] at h; exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- **An old block's byte of the four vectors is apart from the window.** -/
theorem blk_winL (hpre : Pre K Kc m) {d : DataMem} (hH : Heap K m d (hs3 m) []) {q : BitVec 64}
    (h : InAny ((hdL m).map (blkR d · 16)) q) : q.toNat < (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ q.toNat := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  have hb0 : (blkR d v 16).2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have aW := heap_fix hH (hdL_sub hv) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
    (by show stack + K + 8 ≠ 0; omega)
  have hn := blk_nw (hH.vec v (hdL_sub hv))
  dsimp only at aW
  unfold Apart at aW
  unfold NoWrap at hn
  rw [inRange_iff hn] at hin
  omega

/-- **What `round` and its walk keep**: `Body`, `Heap`, region 0 outside `FrL`, the vectors through the walk. -/
theorem rd_memL (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st)
    (hH : Heap K m st.data.dmem (hs3 m) []) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (eS : RoundAD.selfOf st1.data = fa m 488) (eH : RoundAD.hdrs st1.data = hdL m)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : PostZ Kc st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem (hs3 m) [] ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬FrL m q →
        st2.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ v ∈ hs3 m, vecV st1.data.dmem v = vecV st.data.dmem v) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨⟨hfs2, hvec2, -, -, -, -, hsep2, hso2, hsv2⟩, -, hlv2⟩ := hq
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hB.ko.trans hk1
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have hhd : ∀ v ∈ hs3 m, ∀ i < 24, (v = sv m ∧ ((v + BitVec.ofNat 64 i).toNat < (W K m).toNat ∨
      (rspOf m).toNat + 8 ≤ (v + BitVec.ofNat 64 i).toNat)) ∨ ∃ o, v = fa m o ∧ 56 ≤ o ∧ o + 24 ≤ 256 ∧
      (v + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i := fun v hv i hi => by
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hf : ∀ o, 56 ≤ o → o + 24 ≤ 256 → v = fa m o → (∃ o, v = fa m o ∧ 56 ≤ o ∧ o + 24 ≤ 256 ∧
        (v + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i) := fun o a b e =>
      ⟨o, e, a, b, by rw [e, faI_nat hpre (by omega)]⟩
    rcases hv with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    · exact .inr (hf 232 (by decide) (by decide) rfl)
    · exact .inr (hf 56 (by decide) (by decide) rfl)
    · exact .inr (hf 104 (by decide) (by decide) rfl)
  have hH1 : Heap K m st1.data.dmem (hs3 m) [] := heap_lo hpre hH hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩)
    (fun v hv i hi hx => by
      have := hlim _ hx
      rcases hhd v hv i hi with ⟨-, h⟩ | ⟨o, -, -, -, e⟩ <;> omega) hk1
  have hv1 : ∀ v ∈ hs3 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (fun i hi hx => by
      have := hlim _ hx
      rcases hhd v hv i hi with ⟨-, h⟩ | ⟨o, -, -, -, e⟩ <;> omega) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx; omega
  have eB : RoundAD.blks st1.data = (hdL m).map (blkR st1.data.dmem · 16) := by unfold RoundAD.blks; rw [eH]
  have hYc := fun q (h : InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) => yr_casesL hpre hsp1 eS eH h
  -- A window byte outside `FrL` is not written.
  have hwin : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬FrL m q →
      ¬(InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) := fun q a b c h => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega) b
    rcases hYc q h with h | h | h | h | h | h
    · exact c h
    · rw [inRange_iff hvn] at h; omega
    · have := blk_winL hpre hH1 h; omega
    · exact nb h
    · omega
    · rw [h] at hm1; exact absurd hm1 (by decide)
  -- A byte of an old block: `sums`' entry block or not data memory at the entry.
  have hBs : ∀ q, InAny ((hdL m).map (blkR st1.data.dmem · 16)) q →
      InRange (sBlk m).1 (sBlk m).2 q ∨ m.dmem.get? q = none := fun q ⟨b, hb, hin⟩ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    have hnew := hH1.new _ (List.mem_append_left _ (List.mem_map_of_mem (hdL_sub hu)))
    have e := off_eq q (blkR st1.data.dmem u 16).1
    by_cases hs : InRange (sBlk m).1 (sBlk m).2 q
    · exact .inl hs
    · have := hnew _ hin (by rw [e]; exact hs); rw [e] at this; exact .inr this
  -- `Heap` after.
  have hnv : ∀ v ∈ hdL m, VecAt st2.data.dmem v 16 ∧ ∀ i < (blkR st2.data.dmem v 16).2,
      InAny ((hdL m).map (blkR st1.data.dmem · 16)) ((blkR st2.data.dmem v 16).1 + BitVec.ofNat 64 i) ∨
        st1.data.dmem.get? ((blkR st2.data.dmem v 16).1 + BitVec.ofNat 64 i) = none := fun v hv => by
    obtain ⟨a, b⟩ := hvec2 v (by rw [eH]; exact hv)
    refine ⟨a, fun i hi => ?_⟩
    have := b i hi
    rwa [eB] at this
  have hsN : ADCallees.Sep ((hdL m).map (blkR st2.data.dmem · 16) ++ [(base, size)]) := by
    rw [eH] at hsep2
    simp only [hdL, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hsep2 ⊢
    unfold ADCallees.Sep at hsep2 ⊢
    refine List.Pairwise.sublist ?_ hsep2
    open List.Sublist in
    exact cons _ (cons _ (cons _ (cons _ (cons _ (cons_cons _ (cons_cons _ (cons_cons _ (cons_cons _
      (cons _ (cons_cons _ .slnil))))))))))
  have hkp : KeptOut st1.data.dmem st2.data.dmem (InAny ((hdL m).map (blkR st1.data.dmem · 16))) :=
    fun q hn hq => hsv2.2.1 q (by rw [eB]; exact hn) hq
  have hH2 := heap_rdL hpre hH1 hko1 hnv hsN
  -- `Body` after.
  have hf12 := hf1.trans hso2
  have hY : ∀ q, (InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) → Lo K m q ∨ InRange base size q ∨
      st.data.dmem.get? q = none ∨ m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q ∨
      InRange (sv m) 24 q := fun q h => by
    rcases hYc q h with h | h | h | h | h | h
    · exact .inl (lo_nat hpre (by unfold FrL at h; omega) (by unfold FrL at h; omega))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · rcases hBs q h with h | h
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inl ⟨by omega, by omega⟩
    · refine .inr (.inr (.inl ?_))
      cases hq : st.data.dmem.get? q with
      | none => rfl
      | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; cases this
  have hB2 : Body K m st2 := body_rd2 (pc := st2.pc) hpre hB hf12 hY (KeptOut.trans' hk1 hkp) hBs
    (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q hq hn =>
      (hlv2 q (hko1 q hn hq) (by
        rw [eB]; intro hb
        rcases hBs q hb with h | h
        · exact hn h
        · rw [h] at hq; cases hq)).trans
      (live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q)
  exact ⟨hB2, hH2, fun q a b c => hf12 q (hwin q a b c), hv1⟩

end

end

end X86.Pilot.ADLR
