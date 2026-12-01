module

public import X86.Pilot.ADHigh5

/-!
# `aggregate_deferred_claims`'s high rounds: memory after a high round's `round` (`rd_mem`)

From a cut's `Body` and `Heap` (the seven vectors), through a walk writing the return slot and `round` on the four
vectors `hdH`: `Body`, `Heap`, the three other vectors (`oth`) and region 0's bytes outside `FrH` kept.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What `round` and its walk keep**: `Body`, `Heap`, the others, region 0 outside `FrH`. -/
theorem rd_mem (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st)
    (hH : Heap K m st.data.dmem (hs5 m) []) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (eS : RoundAD.selfOf st1.data = fa m 488) (eH : RoundAD.hdrs st1.data = hdH m)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : PostZ Kc st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem (hs5 m) [] ∧
      (∀ v ∈ oth m, vecV st2.data.dmem v = vecV st.data.dmem v ∧ ptrAt st2.data.dmem v = ptrAt st.data.dmem v) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬FrH m q →
        st2.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ v ∈ hs5 m, vecV st1.data.dmem v = vecV st.data.dmem v) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨⟨hfs2, hvec2, -, -, -, -, hsep2, hso2, hsv2⟩, -, hlv2⟩ := hq
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hB.ko.trans hk1
  -- The seven headers' bytes: `sums`' outside the window, the others in region 0 above its base plus 56.
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have hhd : ∀ v ∈ hs5 m, ∀ i < 24, (v = sv m ∧ ((v + BitVec.ofNat 64 i).toNat < (W K m).toNat ∨
      (rspOf m).toNat + 8 ≤ (v + BitVec.ofNat 64 i).toNat)) ∨ ∃ o, v = fa m o ∧ 56 ≤ o ∧ o + 24 ≤ 256 ∧
      (v + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i := fun v hv i hi => by
    simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hf : ∀ o, 56 ≤ o → o + 24 ≤ 256 → v = fa m o → (∃ o, v = fa m o ∧ 56 ≤ o ∧ o + 24 ≤ 256 ∧
        (v + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i) := fun o a b e =>
      ⟨o, e, a, b, by rw [e, faI_nat hpre (by omega)]⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    · exact .inr (hf 232 (by decide) (by decide) rfl)
    · exact .inr (hf 56 (by decide) (by decide) rfl)
    · exact .inr (hf 104 (by decide) (by decide) rfl)
    · exact .inr (hf 128 (by decide) (by decide) rfl)
    · exact .inr (hf 208 (by decide) (by decide) rfl)
    · exact .inr (hf 80 (by decide) (by decide) rfl)
  have hH1 : Heap K m st1.data.dmem (hs5 m) [] := heap_lo hpre hH hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩)
    (fun v hv i hi hx => by
      have := hlim _ hx
      rcases hhd v hv i hi with ⟨-, h⟩ | ⟨o, -, -, -, e⟩ <;> omega) hk1
  have hv1 : ∀ v ∈ hs5 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (fun i hi hx => by
      have := hlim _ hx
      rcases hhd v hv i hi with ⟨-, h⟩ | ⟨o, -, -, -, e⟩ <;> omega) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx; omega
  -- What may change.
  have hW : (MallocKit.W Kc st1.data).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp1, toNat_below (by omega)]
  have eB : RoundAD.blks st1.data = (hdH m).map (blkR st1.data.dmem · 16) := by unfold RoundAD.blks; rw [eH]
  have hYc := fun q (h : InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) => yr_cases hpre hsp1 eS eH h
  -- A window byte outside `FrH` is not written.
  have hwin : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬FrH m q →
      ¬(InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) := fun q a b c h => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega) b
    rcases hYc q h with h | h | h | h | h
    · exact c h
    · have := blk_win hpre hH1 h; omega
    · exact nb h
    · omega
    · rw [h] at hm1; exact absurd hm1 (by decide)
  -- A byte of an old block: `sums`' entry block or not data memory at the entry.
  have hBs : ∀ q, InAny ((hdH m).map (blkR st1.data.dmem · 16)) q →
      InRange (sBlk m).1 (sBlk m).2 q ∨ m.dmem.get? q = none := fun q ⟨b, hb, hin⟩ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    have hnew := hH1.new _ (List.mem_append_left _ (List.mem_map_of_mem (hdH_sub hu)))
    have e := off_eq q (blkR st1.data.dmem u 16).1
    by_cases hs : InRange (sBlk m).1 (sBlk m).2 q
    · exact .inl hs
    · have := hnew _ hin (by rw [e]; exact hs); rw [e] at this; exact .inr this
  -- The others' headers and elements are not written.
  have hoh : ∀ v ∈ oth m, ∀ i < 24, ¬(InLim m [(0, 0, 8)] (v + BitVec.ofNat 64 i) ∨
      ADRound.Dty Kc st1.data (v + BitVec.ofNat 64 i)) := fun v hv i hi h => by
    simp only [oth, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by
        rw [inRange_iff hvn, toNat_add_ofNat _ _ (by omega)]; omega
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      rcases hYc _ h with h | ⟨b, hb, hin'⟩ | h | h | h
      · unfold FrH at h; omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hb0 : (blkR st1.data.dmem u 16).2 ≠ 0 := fun h0 => by unfold InRange at hin'; omega
        have aS := heap_fix hH1 (hdH_sub hu) (r := (sv m, 24)) (by simp [fixL]) hb0 (by simp)
        exact not_inRange_of_apart aS.symm hpre.sNw (blk_nw (hH1.vec u (hdH_sub hu))) hi hin'
      · exact hnb h
      · omega
      · have hsvb : (sv m, 24) ≠ (base, size) := fun he => by
          have h0 : size ≠ 0 := by have := hpre.szPos; omega
          have ab : Apart (sv m) 24 base size :=
            Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
          simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2⟩ := he
          unfold Apart at ab
          rw [e1] at ab
          omega
        have := fix_map hpre hko1 (sv m, 24) (by simp [fixL]) hsvb i hi
        rw [h] at this; exact absurd this (by decide)
    · have e := faI_nat hpre (o := 104) (i := i) (by omega)
      exact hwin _ (by omega) (by omega) (by unfold FrH; omega) h
    · have e := faI_nat hpre (o := 208) (i := i) (by omega)
      exact hwin _ (by omega) (by omega) (by unfold FrH; omega) h
  have hel : ∀ v ∈ oth m, ∀ i < 16 * lenAt st1.data.dmem v, ¬(InLim m [(0, 0, 8)]
      (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        ADRound.Dty Kc st1.data (ptrAt st1.data.dmem v + BitVec.ofNat 64 i)) :=
    fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 (oth_sub hv) hi
    have hV := hH1.vec v (oth_sub hv)
    have hle := hV.le
    have hc : capAt st1.data.dmem v ≠ 0 := by omega
    have eb : blkR st1.data.dmem v 16 = (ptrAt st1.data.dmem v, capAt st1.data.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hc]
    rcases hYc _ h with h | h | h | h | h
    · unfold FrH at h; omega
    · have := oth_out hH1 v hv i (by rw [eb]; dsimp only; omega)
      rw [eb] at this
      exact this h
    · exact nb h
    · omega
    · rw [h] at hm1; exact absurd hm1 (by decide)
  -- `Heap` after.
  have hnv : ∀ v ∈ hdH m, VecAt st2.data.dmem v 16 ∧ ∀ i < (blkR st2.data.dmem v 16).2,
      InAny ((hdH m).map (blkR st1.data.dmem · 16)) ((blkR st2.data.dmem v 16).1 + BitVec.ofNat 64 i) ∨
        st1.data.dmem.get? ((blkR st2.data.dmem v 16).1 + BitVec.ofNat 64 i) = none := fun v hv => by
    obtain ⟨a, b⟩ := hvec2 v (by rw [eH]; exact hv)
    refine ⟨a, fun i hi => ?_⟩
    have := b i hi
    rwa [eB] at this
  have hsN : ADCallees.Sep ((hdH m).map (blkR st2.data.dmem · 16) ++ [(base, size)]) := by
    rw [eH] at hsep2
    simp only [hdH, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hsep2 ⊢
    unfold ADCallees.Sep at hsep2 ⊢
    refine List.Pairwise.sublist ?_ hsep2
    open List.Sublist in
    exact cons _ (cons _ (cons _ (cons _ (cons _ (cons_cons _ (cons_cons _ (cons_cons _ (cons_cons _
      (cons _ (cons_cons _ .slnil))))))))))
  have hw2 : ∀ v ∈ oth m, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hso2.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hoh v hv _ (by omega) (.inr hx)
  have hkp : KeptOut st1.data.dmem st2.data.dmem (InAny ((hdH m).map (blkR st1.data.dmem · 16))) :=
    fun q hn hq => hsv2.2.1 q (by rw [eB]; exact hn) hq
  obtain ⟨hH2, -⟩ := heap_rd hpre hH1 hko1 hnv hsN hw2 (fun q hq hn => hlv2 q hq (by rw [eB]; exact hn)) hkp
  -- `Body` after.
  have hf12 := hf1.trans hso2
  have hY : ∀ q, (InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc st1.data q) → Lo K m q ∨ InRange base size q ∨
      st.data.dmem.get? q = none ∨ m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q := fun q h => by
    rcases hYc q h with h | h | h | h | h
    · exact .inl (lo_nat hpre (by unfold FrH at h; omega) (by unfold FrH at h; omega))
    · rcases hBs q h with h | h
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inl ⟨by omega, by omega⟩
    · refine .inr (.inr (.inl ?_))
      cases hq : st.data.dmem.get? q with
      | none => rfl
      | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; cases this
  have hB2 : Body K m st2 := body_rd (pc := st2.pc) hpre hB hf12 hY (KeptOut.trans' hk1 hkp) hBs
    (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q hq hn =>
      (hlv2 q (hko1 q hn hq) (by
        rw [eB]; intro hb
        rcases hBs q hb with h | h
        · exact hn h
        · rw [h] at hq; cases hq)).trans
      (live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q)
  refine ⟨hB2, hH2, fun v hv => ⟨?_, ?_⟩, fun q a b c => hf12 q (hwin q a b c), hv1⟩
  · rw [← hv1 v (oth_sub hv)]
    exact vecV_keep hso2 (fun i hi hx => hoh v hv i hi (.inr hx)) fun i hi hx => hel v hv i hi (.inr hx)
  · have e2 : ptrAt st2.data.dmem v = ptrAt st1.data.dmem v := hw2 v hv 8 (by decide)
    have e1 : ptrAt st1.data.dmem v = ptrAt st.data.dmem v := hf1.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have := hlim _ hx
      rcases hhd v (oth_sub hv) (8 + i) (by omega) with ⟨-, h⟩ | ⟨o, -, -, -, e⟩ <;> omega
    rw [e2, e1]

end

end

end X86.Pilot.ADHigh
