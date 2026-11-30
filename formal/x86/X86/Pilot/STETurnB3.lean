module

public import X86.Pilot.STETurnB2

/-!
# `Hints::extend`: `grow_amortized` in a turn

`gr_pre`: at `grow_amortized(y, len, k, 8, 24)`'s call, `len + k` past the capacity, its precondition; `gr_win`,
`gr_fit`: its window in `Hints::extend`'s, the new capacity's bytes far from `2 ^ 63`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

section
variable {m mg : MachineData} {t i : Nat} {d : DataMem}

/-- `grow_amortized`'s window lies in `Hints::extend`'s. -/
theorem gr_win (hK : 344 ≤ K) (hp : Pre K o hs os m) (hsp : rspOf mg = B m) {q : BitVec 64} {n : Nat}
    (hn : n ≤ stack + 208) (h : InRange (GrowAmortized.W mg) n q) : InRange (W K m) (stack + K) q := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hW : (GrowAmortized.W mg).toNat = (rspOf m).toNat - 64 - (stack + 200) := by
    unfold GrowAmortized.W
    rw [hsp, toNat_below (by unfold B; omega)]
    unfold B
    omega
  rw [inRange_iff (by omega), hW] at h
  rw [inRange_iff (by omega)]
  omega

theorem gr_fit (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) (hc : capAt d (sA d (selfOf m) i) <
    lenAt d (sA d (selfOf m) i) + kOf os t) :
    max (GrowAmortized.minNZ 24) (max (2 * capAt d (sA d (selfOf m) i)) (lenAt d (sA d (selfOf m) i) + kOf os t)) *
      24 ≤ 2 ^ 63 - 8 := by
  have := len_k hp ha
  have h4 : GrowAmortized.minNZ 24 = 4 := by decide
  rw [h4]
  omega

/-- **`grow_amortized`'s precondition.** -/
theorem gr_pre (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d)
    (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)))
    (hd : SameOutside d mg.dmem (InRange (W K m) (stack + K))) (hk : Kept d mg.dmem)
    (hs : GrowAmortized.selfOf mg = sA d (selfOf m) i) (hl : GrowAmortized.lenOf mg = lenAt d (sA d (selfOf m) i))
    (had : GrowAmortized.addOf mg = kOf os t) (hal : GrowAmortized.alignOf mg = 8) (he : GrowAmortized.elemOf mg = 24)
    (hsp : rspOf mg = B m) (hdf : mg.df = m.df)
    (hc : capAt d (sA d (selfOf m) i) < lenAt d (sA d (selfOf m) i) + kOf os t) : GrowAmortized.PreNN mg := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have kh : KB d mg.dmem (sA d (selfOf m) i) 24 := fun u hu => hd _ (g.yX u hu)
  obtain ⟨cw, pw, -⟩ := hdr_at (x := sA d (selfOf m) i) (x' := sA d (selfOf m) i) kh (Nat.le_refl _)
  have hcap : GrowAmortized.capOf mg = capAt d (sA d (selfOf m) i) := by
    unfold GrowAmortized.capOf; rw [hs]; unfold capAt at *; rw [cw]
  have hptr : GrowAmortized.ptrOf mg = ptrAt d (sA d (selfOf m) i) := by unfold GrowAmortized.ptrOf; rw [hs]; exact pw
  have hW : (GrowAmortized.W mg).toNat = (rspOf m).toNat - 64 - (stack + 200) := by
    unfold GrowAmortized.W
    rw [hsp, toNat_below (by unfold B; omega)]
    unfold B
    omega
  have wM : Mapped mg.dmem (W K m) (stack + K + 8) := (winM hp ha.hx).of_kept hk
  obtain ⟨gM, gN⟩ := sub_ok (b := GrowAmortized.W mg) (n := stack + 208) wM hp.stk.wNw (by omega) (by omega)
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ u < n, ¬InRange (W K m) (stack + K) (a + BitVec.ofNat 64 u)) →
      Apart a n (GrowAmortized.W mg) (stack + 208) := by
    intro a n hN hn hX
    refine (apart_of_out (a := GrowAmortized.W mg) (n := stack + 208) gN (by omega) hn fun u hu h => hX u hu ?_).symm
    exact gr_win hK hp hsp (Nat.le_refl _) h
  have hlv := g.live_eq hd
  have hg := hp.stk.wG
  unfold Apart at hg
  have sM : Mapped mg.dmem (GrowAmortized.selfOf mg) 16 := by rw [hs]; exact (g.yM.of_kept hk).mono (by decide)
  have sN : NoWrap (GrowAmortized.selfOf mg) 16 := by rw [hs]; exact g.yN.mono (by decide)
  have sG : Apart (GrowAmortized.selfOf mg) 16 base size := by rw [hs]; exact g.yG.mono (by decide) (Nat.le_refl _)
  have sW : Apart (GrowAmortized.selfOf mg) 16 (GrowAmortized.W mg) (stack + 208) := by
    rw [hs]; exact (off g.yN (by decide) g.yX).mono (by decide) (Nat.le_refl _)
  have hsp' : stack + 200 ≤ (rspOf mg).toNat := by rw [hsp]; unfold B; omega
  have hal' : (rspOf mg).toNat % 16 = 8 := by rw [hsp]; unfold B; have := hp.al; omega
  have wG : Apart (GrowAmortized.W mg) (stack + 208) base size := by unfold Apart; omega
  have req : GrowAmortized.lenOf mg + GrowAmortized.addOf mg < 2 ^ 64 := by
    rw [hl, had]; have := len_k hp ha; omega
  refine ⟨⟨by rw [hal]; decide, by rw [he]; decide, by rw [hcap, he]; exact g.yv.capOk, hsp', hal', gM, gN, wG,
    sM, sN, sG, sW, fun h0 => ?_, hdf.trans hp.stk.df⟩, req, ?_⟩
  · rw [hcap] at h0
    rw [hcap, he, hptr, hs]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := g.yv.own h0
    have hb := blk_of (e := 24) h0
    have YX := g.YX
    rw [hb] at YX
    have hpos : 0 < capAt d (sA d (selfOf m) i) * 24 := by
      have := Nat.mul_ne_zero h0 (show (24 : Nat) ≠ 0 by decide)
      omega
    exact ⟨o1, by rw [hlv]; exact o2, o3.of_kept hk, o4, o5, off o4 hpos YX, o6.mono (Nat.le_refl _) (by decide)⟩
  · unfold GrowAmortized.newCap
    rw [hcap, hl, had, he, hal]
    exact gr_fit hp ha hc

end

end

end X86.Pilot.STE
