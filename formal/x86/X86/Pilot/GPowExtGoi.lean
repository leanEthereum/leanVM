module

public import X86.Pilot.GPowExtStep

/-!
# `GPow::extend`: `coarse.get_or_insert(pow[k], k)` on the loop's memory

`Inv.goi`: from `get_or_insert`'s contract (`PostNz`) at a multiple `k` of 64, the loop's invariant one turn on.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- **The coarse map's step**: the loop's invariant after `get_or_insert(pow[K], K)`. -/
theorem Inv.goi {m : MachineData} (hpre : Pre m) {K : Nat} (hlo : a0 m ≤ K) (hKu : K ≤ upOf m) (hK : K % 64 = 0)
    {mc mc' : MachineData} (hI : Inv m (K + 1) K mc.dmem)
    (hs : GetOrInsert.selfOf mc = selfOf m + BitVec.ofNat 64 56) (hsp : rspOf mc = F m) (hdf : mc.df = false)
    (hkey : GetOrInsert.keyOf mc = pw mc.dmem (selfOf m) K) (hval : GetOrInsert.valOf mc = BitVec.ofNat 64 K)
    (hq : GetOrInsert.PostNz mc mc') : Inv m (K + 1) (K + 1) mc'.dmem := by
  have hP := goiPre hpre hI hs hsp hdf
  have hup := hpre.up
  have hcl := hpre.cl
  have hcL := hI.cLen
  have hl : mL mc.dmem (GetOrInsert.selfOf mc) < 2 ^ 37 := by rw [hs]; omega
  obtain ⟨hcrs', hIs'⟩ := MapOk.post hP hq (by rw [hs]; exact hI.crs) hl
  rw [hs] at hcrs' hIs'
  have hq1 := hq.1
  obtain ⟨⟨-, -, h24, -, -, -, hmap, hnw, hblk, hfr, hsv⟩, -⟩ := hq
  obtain ⟨n2, -, n63, -⟩ := GetOrInsert.nnOf_ok hP
  have eC : GetOrInsert.ptrW mc = mP mc.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold GetOrInsert.ptrW mP
    rw [hs]
  have eN : GetOrInsert.nOf mc = mN mc.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold GetOrInsert.nOf GetOrInsert.nW mN
    rw [hs]
  have eQ : GetOrInsert.qOut mc mc' = mP mc'.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold GetOrInsert.qOut mP
    rw [hs]
  have eL : GetOrInsert.lenOf mc = mL mc.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold GetOrInsert.lenOf GetOrInsert.lenW mL
    rw [hs]
  have eNN : GetOrInsert.nnOf mc = mN mc'.dmem (selfOf m + BitVec.ofNat 64 56) := by
    rw [hIs'.1]
    show GetOrInsert.n1 (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) = _
    rw [eN, eL]
    rfl
  obtain ⟨eW, eW2⟩ := wr_win hpre hsp
  have gp := hpre.gp
  have aw := hpre.aw
  have sn := gp.sNw
  have hcap := hI.cap
  have hc0 : 0 < capW mc.dmem (selfOf m) * 8 := by omega
  -- What `get_or_insert` writes misses a range of data memory apart from the coarse header and table, the registry
  -- and its window.
  have outWr : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → 0 < k → Mapped mc.dmem b k →
      Apart b k (selfOf m + BitVec.ofNat 64 56) 32 →
      (mN mc.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
        Apart b k (mP mc.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN mc.dmem (selfOf m + BitVec.ofNat 64 56))) →
      Apart b k base size → Apart b k (WE m) (stack + 288) →
      ∀ i < k, ¬GetOrInsert.Wr mc (GetOrInsert.qOut mc mc') (b + BitVec.ofNat 64 i) := by
    intro b k hb hk hm h1 h2 h3 h4 i hi hx
    rcases hx with hx | hx | hx | hx | hx
    · rw [hs] at hx
      exact not_inRange_of_apart h1 hb (sn.shift (by omega) (by omega)) hi hx
    · rw [eC, eN] at hx
      by_cases hn : mN mc.dmem (selfOf m + BitVec.ofNat 64 56) = 0
      · rw [hn] at hx
        unfold InRange at hx
        omega
      · exact not_inRange_of_apart (h2 hn) hb (hI.crs.tbl hn).2.1 hi hx
    · exact not_inRange_of_apart (post_apart hP hq1 hm hb hk fun hn => by
        rw [eC, eN]; rw [eN] at hn; exact (h2 hn).symm).symm hb hnw hi hx
    · exact not_inRange_of_apart h3 hb base_nw hi hx
    · have h4' := h4
      unfold Apart at h4'
      exact not_inRange_of_apart (by unfold Apart; omega_only [h4', eW, eW2]) hb
        ((win_sub hpre (x := WR 160 mc) (n := stack + 200) (by omega) (by omega)).2.1.mono (by omega)) hi hx
  have lvBlk : ∀ q, (mc.dmem.get? q).isSome →
      (mN mc.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 → q ≠ mP mc.dmem (selfOf m + BitVec.ofNat 64 56)) →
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
  have hng : ¬GetOrInsert.grOf mc → GetOrInsert.nnOf mc = GetOrInsert.nOf mc := fun hg => by
    have hg' : ¬GetOrInsert.grows (GetOrInsert.nOf mc) (GetOrInsert.lenOf mc) := hg
    unfold GetOrInsert.nnOf GetOrInsert.n1
    simp only [hg', ↓reduceIte]
  have hcNew : NewIn m.dmem (selfOf m) (mP mc'.dmem (selfOf m + BitVec.ofNat 64 56))
      (24 * mN mc'.dmem (selfOf m + BitVec.ofNat 64 56)) := by
    rw [← eQ, ← eNN]
    by_cases hg : GetOrInsert.grOf mc
    · exact hI.gl.newIn (hblk.1 hg).1.2.1
    · rw [(hblk.2 hg).1, hng hg, eC, eN]
      exact hI.cNew
  obtain ⟨wM, wN, wF⟩ := win_sub hpre (x := WE m) (n := stack + 288) (Nat.le_refl _) (Nat.le_refl _)
  have m88' : Mapped mc.dmem (selfOf m) 88 := fun i hi => hI.gl.mp _ (f88 hpre i hi) (m88 hpre i hi)
  have h56 : Apart (selfOf m) 24 (selfOf m + BitVec.ofNat 64 56) 32 := by
    have sn' := sn
    unfold NoWrap at sn'
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hs24 := outWr (b := selfOf m) (k := 24) (sn.mono (by decide)) (by decide) (m88'.mono (by decide)) h56
    (fun hn => ((hI.cS hpre hn).mono (Nat.le_refl _) (by decide)).symm) (gp.sG.mono (by decide) (Nat.le_refl _))
    (aw.hs.mono (by decide) (Nat.le_refl _))
  have e0 : word mc'.dmem (selfOf m) = word mc.dmem (selfOf m) := hfr.word fun i hi => by
    have := hs24 i (by omega)
    exact this
  have e8 : ptrW mc'.dmem (selfOf m) = ptrW mc.dmem (selfOf m) := hfr.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs24 _ (by omega)
  have e16 : lenW mc'.dmem (selfOf m) = lenW mc.dmem (selfOf m) := by
    unfold lenW
    rw [hfr.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs24 _ (by omega)]
  have hc : capW mc'.dmem (selfOf m) = capW mc.dmem (selfOf m) := by unfold capW; rw [e0]
  have hPS := hI.pS hpre
  have hpb := outWr (b := ptrW mc.dmem (selfOf m)) (k := capW mc.dmem (selfOf m) * 8) hI.pNw hc0 hI.pMap
    (apart_part hPS.symm sn (o := 56) (k := 32) (by omega) (by omega)).symm (fun hn => (hI.cP hn).symm) hI.pG
    (hI.pNew.apart hc0 wM wN (by omega) wF)
  have hPC : mN mc.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
      ptrW mc.dmem (selfOf m) ≠ mP mc.dmem (selfOf m + BitVec.ofNat 64 56) := fun hn h => by
    have := not_inRange_of_apart (hI.cP hn).symm hI.pNw (hI.crs.tbl hn).2.1 (i := 0) hc0
    rw [BitVec.add_zero, h] at this
    exact this (by have := inRange_add (hI.crs.tbl hn).2.1 (i := 0) (by omega); rwa [BitVec.add_zero] at this)
  have hnC : ∀ q, ¬Fr m.dmem (selfOf m) q → (m.dmem.get? q).isSome →
      ¬InRange (mP mc.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN mc.dmem (selfOf m + BitVec.ofNat 64 56)) q :=
    fun q hF hq hx => by
      obtain ⟨e, hlt⟩ := inRange_at hx
      rcases hI.cNew _ hlt with h | h
      · rw [← e] at h
        exact hF h
      · rw [← e] at h
        rw [h] at hq
        exact absurd hq (by simp)
  have hst := MapIs.step hI.cIs (fun hn => by rw [← hI.cIs.1] at hn ⊢; exact hI.crs.pow hn)
    (by rw [← hI.cIs.1]; have := hI.crs.big; omega) hIs'
  rw [hkey, hI.pv K (by omega), hval] at hst
  have ecrs : crsM (c0 m) (p0 m) (a0 m) (K + 1 - a0 m) =
      stepM (crsM (c0 m) (p0 m) (a0 m) (K - a0 m)) (powM (p0 m) (a0 m) K) (BitVec.ofNat 64 K) := by
    rw [show K + 1 - a0 m = (K - a0 m) + 1 by omega, crsM, show a0 m + (K - a0 m) = K by omega]
    simp only [hK, ↓reduceIte]
  have hLo := lenOut_le (stOf mc.dmem (selfOf m + BitVec.ofNat 64 56)).1
    (stOf mc.dmem (selfOf m + BitVec.ofNat 64 56)).2.1 (stOf mc.dmem (selfOf m + BitVec.ofNat 64 56)).2.2
    (GetOrInsert.keyOf mc)
  have hL' := hIs'.2.1
  refine ⟨⟨(hI.gl.so.trans hfr).mono fun q hq => ?_, fun q hF hq => hsv.2.1 q (fun hx => ?_) (hI.gl.mp q hF hq),
    fun q hF hq => (lvBlk q (hI.gl.mp q hF hq) fun hn h => ?_).trans (hI.gl.lv q hF hq)⟩,
    by rw [e16]; exact hI.len, by rw [hc]; exact hcap, by rw [hc]; exact hI.capOk, by rw [e8]; exact hI.pNz,
    by rw [e8, hc, lvBlk _ (by have := hI.pMap 0 hc0; rwa [BitVec.add_zero] at this) hPC]; exact hI.pLive,
    by rw [e8, hc]; exact fun i hi => hsv.2.1 _ (fun hx => hpb i hi (.inr (.inl hx))) (hI.pMap i hi),
    by rw [e8, hc]; exact hI.pNw, by rw [e8, hc]; exact hI.pG, by rw [e8, hc]; exact hI.pNew, fun j hj => ?_, hcrs',
    by rw [ecrs]; exact hst, hcNew, ?_, fun hn => ?_⟩
  · rcases hq with hq | hx
    · exact hq
    rcases hx with hx | hx | hx | hx | hx
    · rw [hs] at hx
      exact .inr (.inl hx)
    · rw [eC, eN] at hx
      obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e]
      exact hI.cNew.chg hlt
    · rw [eQ, eNN] at hx
      obtain ⟨e, hlt⟩ := inRange_at hx
      rw [e]
      exact hcNew.chg hlt
    · exact .inr (.inr (.inr (.inl hx)))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      have wn := (win_sub hpre (x := WR 160 mc) (n := stack + 200) (by omega) (by omega)).2.1
      rw [inRange_iff (wn.mono (by omega))] at hx
      rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack))]
      omega_only [hx, eW, eW2]
  · rw [eC, eN] at hx
    exact hnC q hF hq hx
  · rw [h] at hF hq
    exact hnC _ hF hq (by have := inRange_add (hI.crs.tbl hn).2.1 (i := 0) (by omega); rwa [BitVec.add_zero] at this)
  · unfold pw
    rw [e8, hfr.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpb _ (by omega)]
    exact hI.pv j hj
  · rw [hL']
    have e2 : (stOf mc.dmem (selfOf m + BitVec.ofNat 64 56)).2.2 = mL mc.dmem (selfOf m + BitVec.ofNat 64 56) := rfl
    show GetOrInsert.lenOut _ _ _ _ ≤ _
    omega
  · rw [← eQ, ← eNN, e8, hc]
    exact post_apart hP hq1 hI.pMap hI.pNw hc0 fun hn' => by
      rw [eC, eN]
      rw [eN] at hn'
      exact hI.cP hn'

end

end

end X86.Pilot.GPowX
