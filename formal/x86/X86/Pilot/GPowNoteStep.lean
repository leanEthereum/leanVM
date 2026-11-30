module

public import X86.Pilot.GPowNoteGoi

/-!
# `GPow::note`: the `GPowOk` after `index.get_or_insert`

`goiStep`: `get_or_insert(key, value)` on the index map of a `GPowOk` at `s` (RDI `s + 24`).
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

section
variable [AllocModel]

/-- The three headers of a `GPowOk` are data memory. -/
theorem gpM88 {d : DataMem} {s : BitVec 64} (gp : GPowOk d s) : Mapped d s 88 := by
  have e : s + BitVec.ofNat 64 56 = s + BitVec.ofNat 64 (24 + 32) := rfl
  exact Mapped.append (Mapped.append gp.sMap gp.idx.hMap) (by rw [← e]; exact gp.crs.hMap)

/-- **`get_or_insert` on the index map**: a `GPowOk` again, the index map one step on, the powers and the coarse map
kept, `GlN` over the call's window, the new index table made of the old one and fresh bytes. -/
theorem goiStep {s : BitVec 64} {mc mc' : MachineData} (gp : GPowOk mc.dmem s)
    (hs : GetOrInsert.selfOf mc = s + BitVec.ofNat 64 24) (hP : GetOrInsert.Pre mc)
    (hq : GetOrInsert.PostNz mc mc') (aw : Away mc.dmem s (WR 160 mc) (stack + 192))
    (hl : mL mc.dmem (s + BitVec.ofNat 64 24) < 2 ^ 37) :
    GPowOk mc'.dmem s ∧
      MapIs mc'.dmem (s + BitVec.ofNat 64 24) (stepM (stOf mc.dmem (s + BitVec.ofNat 64 24))
        (GetOrInsert.keyOf mc) (GetOrInsert.valOf mc)) ∧
      GlN mc.dmem s (WR 160 mc) (stack + 192) mc'.dmem ∧
      NewInN mc.dmem s (mP mc'.dmem (s + BitVec.ofNat 64 24)) (24 * mN mc'.dmem (s + BitVec.ofNat 64 24)) ∧
      ptrW mc'.dmem s = ptrW mc.dmem s ∧ capW mc'.dmem s = capW mc.dmem s ∧ lenW mc'.dmem s = lenW mc.dmem s ∧
      (∀ j < capW mc.dmem s, pw mc'.dmem s j = pw mc.dmem s j) ∧
      MapIs mc'.dmem (s + BitVec.ofNat 64 56) (stOf mc.dmem (s + BitVec.ofNat 64 56)) ∧
      mP mc'.dmem (s + BitVec.ofNat 64 56) = mP mc.dmem (s + BitVec.ofNat 64 56) := by
  have sn := gp.sNw
  have sn' : s.toNat + 88 ≤ 2 ^ 64 := sn
  have hidx := gp.idx
  have hqq := hq
  obtain ⟨hidx', hIs'⟩ := MapOk.post hP hq (by rw [hs]; exact hidx) (by rw [hs]; exact hl)
  rw [hs] at hidx' hIs'
  have hq1 := hq.1
  obtain ⟨⟨-, -, -, -, -, -, -, -, hblk, hfr, hsv⟩, -⟩ := hq
  have eC : GetOrInsert.ptrW mc = mP mc.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.ptrW mP
    rw [hs]
  have eN : GetOrInsert.nOf mc = mN mc.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.nOf GetOrInsert.nW mN
    rw [hs]
  have eQ : GetOrInsert.qOut mc mc' = mP mc'.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.qOut mP
    rw [hs]
  have eL : GetOrInsert.lenOf mc = mL mc.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.lenOf GetOrInsert.lenW mL
    rw [hs]
  have eNN : GetOrInsert.nnOf mc = mN mc'.dmem (s + BitVec.ofNat 64 24) := by
    rw [hIs'.1]
    show GetOrInsert.n1 (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) = _
    rw [eN, eL]
    rfl
  have hm88 := gpM88 gp
  have hc0 : 0 < capW mc.dmem s * 8 := by have := gp.len1; have := gp.lenle; omega
  have a24 : Apart s 24 (s + BitVec.ofNat 64 24) 32 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have a56 : Apart (s + BitVec.ofNat 64 56) 32 (s + BitVec.ofNat 64 24) 32 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  -- The bytes `get_or_insert` leaves: the powers' header, the coarse header, the powers, the coarse table.
  have hs24 := outWr hs hP hqq hidx (sn.mono (by decide)) (by decide) gp.sMap a24
    (fun hn => (gp.iS hn).symm.mono (by decide) (Nat.le_refl _)) (gp.sG.mono (by decide) (Nat.le_refl _))
    (aw.hs.mono (by decide) (Nat.le_refl _))
  have hs56 := outWr hs hP hqq hidx (sn.shift (by decide) (by decide)) (by decide) gp.crs.hMap a56
    (fun hn => apart_part (gp.iS hn).symm sn (o := 56) (k := 32) (by decide) (by decide))
    (apart_part gp.sG sn (o := 56) (k := 32) (by decide) (by decide))
    (apart_part aw.hs sn (o := 56) (k := 32) (by decide) (by decide))
  have hpb := outWr hs hP hqq hidx gp.pNw hc0 gp.pMap
    (apart_part gp.pS.symm sn (o := 24) (k := 32) (by decide) (by decide)).symm (fun hn => gp.pI hn) gp.pG aw.hp
  have hcb : mN mc.dmem (s + BitVec.ofNat 64 56) ≠ 0 → ∀ i < 24 * mN mc.dmem (s + BitVec.ofNat 64 56),
      ¬GetOrInsert.Wr mc (GetOrInsert.qOut mc mc') (mP mc.dmem (s + BitVec.ofNat 64 56) + BitVec.ofNat 64 i) :=
    fun hn => by
      obtain ⟨t1, t2, t3, -⟩ := gp.crs.tbl hn
      exact outWr hs hP hqq hidx t2 (by omega) t1
        (apart_part (gp.cS hn).symm sn (o := 24) (k := 32) (by decide) (by decide)).symm
        (fun hn' => (gp.iC hn' hn).symm) t3 (aw.hc hn)
  have e0 : word mc'.dmem s = word mc.dmem s := hfr.word fun i hi => hs24 i (by omega)
  have e8 : ptrW mc'.dmem s = ptrW mc.dmem s := hfr.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs24 _ (by omega)
  have e16 : lenW mc'.dmem s = lenW mc.dmem s := by
    unfold lenW
    rw [hfr.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs24 _ (by omega)]
  have hc : capW mc'.dmem s = capW mc.dmem s := by unfold capW; rw [e0]
  have hpw : ∀ j < capW mc.dmem s, pw mc'.dmem s j = pw mc.dmem s j := fun j hj => by
    unfold pw
    rw [e8]
    exact hfr.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpb _ (by omega)
  obtain ⟨n2, -, -, -⟩ := GetOrInsert.nnOf_ok hP
  have hng : ¬GetOrInsert.grOf mc → GetOrInsert.nnOf mc = GetOrInsert.nOf mc := fun hg => by
    have hg' : ¬GetOrInsert.grows (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) := hg
    unfold GetOrInsert.nnOf GetOrInsert.n1
    simp only [hg', ↓reduceIte]
  have lvBlk : ∀ q, (mc.dmem.get? q).isSome →
      (mN mc.dmem (s + BitVec.ofNat 64 24) ≠ 0 → q ≠ mP mc.dmem (s + BitVec.ofNat 64 24)) →
      live mc'.dmem q = live mc.dmem q := by
    intro q hq hne
    by_cases hg : GetOrInsert.grOf mc
    · obtain ⟨hF, -, -, ho⟩ := hblk.1 hg
      refine ho q (fun h => ?_) ?_
      · have h0 := hF.2.1 0 (by omega)
        rw [BitVec.add_zero, ← h] at h0
        rw [h0] at hq
        exact absurd hq (by simp)
      · by_cases hn : GetOrInsert.nOf mc = 0
        · exact .inl hn
        · rw [eN] at hn
          exact .inr (by rw [eC]; exact hne hn)
    · exact (hblk.2 hg).2 q
  have hiNew : NewInN mc.dmem s (mP mc'.dmem (s + BitVec.ofNat 64 24))
      (24 * mN mc'.dmem (s + BitVec.ofNat 64 24)) := by
    rw [← eQ, ← eNN]
    intro i hi
    by_cases hg : GetOrInsert.grOf mc
    · exact .inr ((hblk.1 hg).1.2.1 i hi)
    · have hQ := (hblk.2 hg).1
      rw [hng hg, eN] at hi
      have hn : mN mc.dmem (s + BitVec.ofNat 64 24) ≠ 0 := by omega
      rw [hQ, eC]
      exact .inl (.inr (inRange_add (hidx.tbl hn).2.1 hi))
  have hlvC : mN mc.dmem (s + BitVec.ofNat 64 56) ≠ 0 →
      live mc'.dmem (mP mc.dmem (s + BitVec.ofNat 64 56)) = live mc.dmem (mP mc.dmem (s + BitVec.ofNat 64 56)) :=
    fun hn => by
      obtain ⟨t1, -, -, -, -, -, -⟩ := gp.crs.tbl hn
      have h0 := t1 0 (by omega)
      rw [BitVec.add_zero] at h0
      exact lvBlk _ h0 fun hn' => ne_of_apart (gp.iC hn' hn).symm (by omega) (by omega)
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep hfr (fun q hq => ⟨fun h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hs56 _ hlt hq, fun hn h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hcb hn _ hlt hq⟩) hlvC
  have hcN : mN mc'.dmem (s + BitVec.ofNat 64 56) = mN mc.dmem (s + BitVec.ofNat 64 56) := hcIs.1
  have hp0 : (mc.dmem.get? (ptrW mc.dmem s)).isSome := by
    have := gp.pMap 0 hc0
    rwa [BitVec.add_zero] at this
  have hlvP : live mc'.dmem (ptrW mc.dmem s) = live mc.dmem (ptrW mc.dmem s) :=
    lvBlk _ hp0 fun hn => ne_of_apart (gp.pI hn) hc0 (by omega)
  have notOld : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → (mN mc.dmem (s + BitVec.ofNat 64 24) ≠ 0 →
      Apart b k (mP mc.dmem (s + BitVec.ofNat 64 24)) (24 * mN mc.dmem (s + BitVec.ofNat 64 24))) →
      ∀ i < k, ¬InRange (GetOrInsert.ptrW mc) (24 * GetOrInsert.nOf mc) (b + BitVec.ofNat 64 i) := by
    intro b k hb h i hi hx
    rw [eC, eN] at hx
    by_cases hn : mN mc.dmem (s + BitVec.ofNat 64 24) = 0
    · rw [hn] at hx
      unfold InRange at hx
      omega
    · exact not_inRange_of_apart (h hn) hb (hidx.tbl hn).2.1 hi hx
  have hgp : GPowOk mc'.dmem s := by
    refine ⟨fun i hi => hsv.2.1 _ (notOld (sn.mono (by decide))
        (fun hn => (gp.iS hn).symm.mono (by decide) (Nat.le_refl _)) i hi) (gp.sMap i hi), sn, gp.sG,
      by rw [e16]; exact gp.len1, by rw [e16, hc]; exact gp.lenle, by rw [hc]; exact gp.capOk,
      by rw [e8]; exact gp.pNz, by rw [e8, hc, hlvP]; exact gp.pLive,
      by rw [e8, hc]; exact fun i hi => hsv.2.1 _ (notOld gp.pNw (fun hn => gp.pI hn) i hi) (gp.pMap i hi),
      by rw [e8, hc]; exact gp.pNw, by rw [e8, hc]; exact gp.pG, by rw [e8, hc]; exact gp.pS, hidx', hcrs,
      fun _ => ?_, fun hn => ?_, fun _ => ?_, fun hn => ?_, fun _ hn => ?_⟩
    · rw [← eQ, ← eNN]
      exact post_apart hP hq1 hm88 sn (by decide) fun hn => by rw [eC, eN]; rw [eN] at hn; exact gp.iS hn
    · rw [hcN] at hn ⊢
      rw [hcP]
      exact gp.cS hn
    · rw [e8, hc, ← eQ, ← eNN]
      exact (post_apart hP hq1 gp.pMap gp.pNw hc0 fun hn => by
        rw [eC, eN]; rw [eN] at hn; exact (gp.pI hn).symm).symm
    · rw [hcN] at hn ⊢
      rw [e8, hc, hcP]
      exact gp.pC hn
    · rw [hcN] at hn ⊢
      rw [hcP, ← eQ, ← eNN]
      obtain ⟨t1, t2, -⟩ := gp.crs.tbl hn
      exact post_apart hP hq1 t1 t2 (by omega) fun hn' => by rw [eC, eN]; rw [eN] at hn'; exact gp.iC hn' hn
  have hgl : GlN mc.dmem s (WR 160 mc) (stack + 192) mc'.dmem := by
    refine ⟨hfr.mono fun q hq => ?_, fun q hF hq => hsv.2.1 q (fun hx => hF (.inr ?_)) hq,
      fun q hF hq => lvBlk q hq fun hn h => hF (.inr ?_)⟩
    · rcases hq with hx | hx | hx | hx | hx
      · rw [hs] at hx
        exact .inl (hx.widen (by decide) sn (by decide))
      · rw [eC, eN] at hx
        exact .inr (.inl (.inr hx))
      · rw [eQ, eNN] at hx
        obtain ⟨e, hlt⟩ := inRange_at hx
        rw [e]
        rcases hiNew _ hlt with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inl hx)))
    · rw [eC, eN] at hx
      exact hx
    · rw [h]
      have := inRange_add (hidx.tbl hn).2.1 (i := 0) (by omega)
      rwa [BitVec.add_zero] at this
  exact ⟨hgp, hIs', hgl, hiNew, e8, hc, e16, hpw, hcIs, hcP⟩

end

end

end X86.Pilot.GPowN
