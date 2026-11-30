module

public import X86.Pilot.GPowNoteCrs
public import X86.Pilot.GPowNoteShort

/-!
# `GPow::note`: the memory after `extend`

`MemB`: the memory after `extend(k)`, stated against the entry's: a `GPowOk`, `len = k + 1`, the powers and the
coarse map the models', the index map as it was, the new blocks of freed and fresh bytes, `GlN`, the window.
`memB`: from the pushes' frame and `extend`'s postcondition.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

section
variable [AllocModel]

/-- The memory after `extend(k)`, against the entry's. -/
structure MemB (m : MachineData) (d : DataMem) : Prop where
  gp : GPowOk d (selfOf m)
  len : lenW d (selfOf m) = upOf m + 1
  pv : ∀ j ≤ upOf m, pw d (selfOf m) j = powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) j
  crs : MapIs d (selfOf m + BitVec.ofNat 64 56) (crsM (stOf m.dmem (selfOf m + BitVec.ofNat 64 56))
    (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (upOf m + 1 - lenW m.dmem (selfOf m)))
  idx : MapIs d (selfOf m + BitVec.ofNat 64 24) (stOf m.dmem (selfOf m + BitVec.ofNat 64 24))
  iP : mP d (selfOf m + BitVec.ofNat 64 24) = mP m.dmem (selfOf m + BitVec.ofNat 64 24)
  pNew : NewInN m.dmem (selfOf m) (ptrW d (selfOf m)) (capW d (selfOf m) * 8)
  cNew : NewInN m.dmem (selfOf m) (mP d (selfOf m + BitVec.ofNat 64 56)) (24 * mN d (selfOf m + BitVec.ofNat 64 56))
  gl : GlN m.dmem (selfOf m) (WN m) (stack + 312) d
  aw : Away d (selfOf m) (WN m) (stack + 320)
  wM : Mapped d (WN m) (stack + 320)
  fr : ∀ q, FrN d (selfOf m) q → FrN m.dmem (selfOf m) q ∨ m.dmem.get? q = none

/-- **The memory after `extend`**, from the pushes' frame (`d1`) and `extend`'s postcondition (`d2`). -/
theorem memB {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem}
    (hf1 : SameOutside m.dmem d1 (InRange (WN m) (stack + 312))) (hk1 : Kept m.dmem d1)
    (gp2 : GPowOk d2 (selfOf m)) (hlen : lenW d2 (selfOf m) = upOf m + 1)
    (hpv : ∀ j ≤ upOf m, pw d2 (selfOf m) j = powM (pw d1 (selfOf m)) (lenW d1 (selfOf m)) j)
    (hcrs : MapIs d2 (selfOf m + BitVec.ofNat 64 56) (crsM (stOf d1 (selfOf m + BitVec.ofNat 64 56))
      (pw d1 (selfOf m)) (lenW d1 (selfOf m)) (upOf m + 1 - lenW d1 (selfOf m))))
    (hpNew : NewIn d1 (selfOf m) (ptrW d2 (selfOf m)) (capW d2 (selfOf m) * 8))
    (hcNew : NewIn d1 (selfOf m) (mP d2 (selfOf m + BitVec.ofNat 64 56)) (24 * mN d2 (selfOf m + BitVec.ofNat 64 56)))
    (hgl : Gl d1 (selfOf m) (WN m) (stack + 280) d2) : MemB m d2 := by
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  have gp := hpre.gp
  have sn := gp.sNw
  have hup := hpre.up
  have wN' : NoWrap (WN m) (stack + 312) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have wN0 : NoWrap (WN m) (stack + 280) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have wG' : Apart (WN m) (stack + 312) base size :=
    hpre.wG.mono (Nat.add_le_add_left (by decide) stack) (Nat.le_refl _)
  have aw312 : Away m.dmem (selfOf m) (WN m) (stack + 312) :=
    awaySub hpre.aw (Nat.le_refl _) (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)
  obtain ⟨gp1, e8, ec, e16, hpw1, hiIs1, hiP1, hcIs1, hcP1⟩ := GPowOk.frame gp aw312 wN' wG' hf1 hk1
  have hiN1 : mN d1 (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs1.1
  have hcN1 : mN d1 (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := hcIs1.1
  have aw1 := awayCongr hpre.aw e8 ec hiP1 hiN1 hcP1 hcN1
  have wM1 : Mapped d1 (WN m) (stack + 320) := hpre.wMap.of_kept hk1
  have hgl1 : GlN m.dmem (selfOf m) (WN m) (stack + 312) d1 := GlN.of_frame hf1 hk1 wN' wG'
  have hF1 : ∀ q, FrN d1 (selfOf m) q → FrN m.dmem (selfOf m) q ∨ m.dmem.get? q = none :=
    fun q h => .inl (frN_congr e8 ec hiP1 hiN1 hcP1 hcN1 h)
  have ha : 0 < lenW m.dmem (selfOf m) := gp.len1
  have hcap := gp.lenle
  have hpq : ∀ j < lenW m.dmem (selfOf m), pw d1 (selfOf m) j = pw m.dmem (selfOf m) j := fun j hj =>
    hpw1 j (by omega)
  obtain ⟨-, hiIs2, hiP2⟩ := idx_keep gp1
    (awaySub aw1 (Nat.le_refl _) (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)) wN0 hgl
  have hiN2 : mN d2 (selfOf m + BitVec.ofNat 64 24) = mN d1 (selfOf m + BitVec.ofNat 64 24) := hiIs2.1
  -- The window outside `extend`'s freed blocks.
  have wF : ∀ i < stack + 320, ¬Fr d1 (selfOf m) (WN m + BitVec.ofNat 64 i) :=
    notFr hpre.wNw gp1.pNw aw1.hp.symm fun hn => ⟨(gp1.crs.tbl hn).2.1, (aw1.hc hn).symm⟩
  -- `extend`'s freed blocks are `note`'s, against `d1`.
  have hF2 : ∀ q, FrN d2 (selfOf m) q → FrN d1 (selfOf m) q ∨ d1.get? q = none := fun q h => by
    rcases h with (h | h) | h
    · obtain ⟨e, hlt⟩ := inRange_at h
      rw [e]
      exact (hpNew _ hlt).imp_left .inl
    · obtain ⟨e, hlt⟩ := inRange_at h
      rw [e]
      exact (hcNew _ hlt).imp_left .inl
    · unfold FrI at h
      rw [hiP2, hiN2] at h
      exact .inl (.inr h)
  have hF : ∀ q, FrN d2 (selfOf m) q → FrN m.dmem (selfOf m) q ∨ m.dmem.get? q = none := fun q h => by
    rcases hF2 q h with h | h
    · exact hF1 q h
    · refine .inr ?_
      cases hq : m.dmem.get? q with
      | none => rfl
      | some y =>
        have := hk1 q (by rw [hq]; rfl)
        rw [h] at this
        exact absurd this (by simp)
  have hgl2 : GlN d1 (selfOf m) (WN m) (stack + 312) d2 :=
    (GlN.of_gl hgl sn).widen fun q hq => hq.mono (Nat.add_le_add_left (by decide) stack)
  have hgl12 : GlN m.dmem (selfOf m) (WN m) (stack + 312) d2 := hgl1.trans hgl2 hF1 fun _ h => h
  have hc2 := gp2.lenle
  refine ⟨gp2, hlen, fun j hj => ?_, ?_, MapIs.of_st hiIs2 hiIs1, hiP2.trans hiP1,
    NewInN.trans (NewIn.toN hpNew) hgl1 hF1, NewInN.trans (NewIn.toN hcNew) hgl1 hF1, hgl12,
    ⟨aw1.hs, hpNew.apart (by omega) wM1 hpre.wNw (by omega) wF,
      fun hn => by rw [hiN2] at hn ⊢; rw [hiP2]; exact aw1.hi hn,
      fun hn => hcNew.apart (by omega) wM1 hpre.wNw (by omega) wF⟩,
    fun i hi => hgl.mp _ (wF i hi) (wM1 i hi), hF⟩
  · rw [hpv j hj, e16]
    exact powM_congr ha hpq j
  · rw [e16] at hcrs
    refine MapIs.of_eqv hcrs (crsM_congr ha hpq (MapIs.eqv hcIs1) ⟨gp1.crs.pow, gp1.crs.big⟩ ?_)
    have := hpre.cl
    show mL d1 (selfOf m + BitVec.ofNat 64 56) + _ < _
    rw [hcIs1.2.1]
    show mL m.dmem (selfOf m + BitVec.ofNat 64 56) + _ < _
    omega

end

end

end X86.Pilot.GPowN
