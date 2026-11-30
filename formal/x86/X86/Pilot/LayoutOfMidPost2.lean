module

public import X86.Pilot.LayoutOfMidPost

/-!
# `cpu::layout::layout_of`: a `table_blocks` call keeps the turn's bytes

From `TBX` and the calls' state before (`MS`, side `s` next): the frame outside side `s`'s header (`TBX.wk`), the
headers the turn reads (`TBX.hdr`), each byte the blocks or the pending coordinates read (`ym_succ`), and the new
paddings' bytes as such bytes (`pad_ym`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- A byte of one range is off a range apart from it. -/
theorem ap_out {A B a : BitVec 64} {n k : Nat} (h : Apart A n B k) (hA : NoWrap A n) (hB : NoWrap B k)
    (ha : InRange B k a) : ¬InRange A n a := fun hin => by
  rw [inRange_iff hA] at hin
  rw [inRange_iff hB] at ha
  unfold Apart at h
  unfold NoWrap at hA hB
  omega_only [h, hin, ha]

variable [XHost] [AllocModel]

/-- **A byte data memory at the entry** is off side `s`'s old buffers. -/
theorem MS.mOff {m : MachineData} {t : Nat} {d0 d : DataMem} {s : Nat} (h : MS m t d0 s d) (hs : s < 3)
    {a : BitVec 64} (ha : (m.dmem.get? a).isSome) : ¬OBs m s d a ∧ ¬VB m s d a := by
  refine ⟨notIn_blk fun hc => notIn_some ((h.buf s hs).2.2.2 hc).2.2.2.2.2 ha,
    notIn_blk fun hc => notIn_some ((h.vv s hs (Nat.le_refl _)).own hc).2.2.2.2.2 (h.k0 a ha)⟩

section
variable {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}

/-- **A frame word outside side `s`'s header** kept. -/
theorem TBX.wk (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {o : Nat}
    (ho : o + 8 ≤ 944) (hd : o + 8 ≤ 272 + 24 * s ∨ 296 + 24 * s ≤ o) :
    word d' (F m + BitVec.ofNat 64 o) = word md.dmem (F m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine word_congr fun i hi => ?_
  rw [off2]
  have hm : (m.dmem.get? (F m + BitVec.ofNat 64 (o + i))).isSome := by
    have := frM hpre (o := o + i) (n := 1) (by omega_only [ho, hi]) 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hT : (F m + BitVec.ofNat 64 (o + i)).toNat = (F m).toNat + (o + i) :=
    toNat_add_ofNat _ _ (by omega_only [g1, g4, ho, hi])
  have hvT : (vo m s).toNat = (F m).toNat + (272 + 24 * s) := toNat_add_ofNat _ _ (by omega_only [g1, g4, hs])
  obtain ⟨hO, hV⟩ := hms.mOff hs hm
  have hr := word_reg hpre (o := o) (by omega_only [ho]) i hi
  rw [off2] at hr
  refine hx.keep _ (hms.kp _ hm) (.inr (.inr ⟨by omega_only [hT], by omega_only [hT, ho, hi], fun hin => ?_⟩)) hO hV
    hr
  rw [inRange_iff (by rw [hvT]; omega_only [g1, g4, hs]), hvT, hT] at hin
  omega_only [hin, hd, hi]

/-- **A header at frame `o` outside side `s`'s** kept. -/
theorem TBX.hdr (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {o : Nat}
    (ho : o + 24 ≤ 944) (hd : o + 24 ≤ 272 + 24 * s ∨ 296 + 24 * s ≤ o) :
    capAt d' (F m + BitVec.ofNat 64 o) = capAt md.dmem (F m + BitVec.ofNat 64 o) ∧
      ptrAt d' (F m + BitVec.ofNat 64 o) = ptrAt md.dmem (F m + BitVec.ofNat 64 o) ∧
      lenAt d' (F m + BitVec.ofNat 64 o) = lenAt md.dmem (F m + BitVec.ofNat 64 o) := by
  refine ⟨by unfold capAt; rw [hx.wk hpre hms hs (o := o) (by omega_only [ho]) (by omega_only [hd])], ?_, ?_⟩
  · unfold PushKit.ptrAt; rw [off2]; exact hx.wk hpre hms hs (by omega_only [ho]) (by omega_only [hd])
  · unfold lenAt; rw [off2, hx.wk hpre hms hs (o := o + 16) (by omega_only [ho]) (by omega_only [hd])]

theorem TBX.hdrO (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat}
    (hi : i < 3) (hne : i ≠ s) :
    capAt d' (vo m i) = capAt md.dmem (vo m i) ∧ ptrAt d' (vo m i) = ptrAt md.dmem (vo m i) ∧
      lenAt d' (vo m i) = lenAt md.dmem (vo m i) :=
  hx.hdr hpre hms hs (by omega_only [hi]) (by omega_only [hi, hs, hne])

theorem TBX.hdrV (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) (i : Nat) :
    capAt d' (hv m i) = capAt md.dmem (hv m i) ∧ ptrAt d' (hv m i) = ptrAt md.dmem (hv m i) ∧
      lenAt d' (hv m i) = lenAt md.dmem (hv m i) := by
  have := hvO_lt i
  exact hx.hdr hpre hms hs (by omega_only [this]) (.inl (by omega_only [this]))

theorem TBX.rowH (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) :
    rowP m d' = rowP m md.dmem ∧ rowC m d' = rowC m md.dmem ∧
      word d' (F m + 360#64) = word md.dmem (F m + 360#64) := by
  have e := hx.hdr hpre hms hs (o := 344) (by omega_only []) (.inr (by omega_only [hs]))
  refine ⟨?_, e.1, ?_⟩
  · have := e.2.1; unfold PushKit.ptrAt at this; rw [off2] at this; exact this
  · exact hx.wk hpre hms hs (o := 360) (by omega_only []) (.inr (by omega_only [hs]))

/-- **A byte the blocks read**, side `s` done. -/
theorem ym_succ (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {a : BitVec 64}
    (ha : YM m s md.dmem a) : YM m (s + 1) d' a := by
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := ha
  have hO : ¬OBs m s md.dmem a := notIn_blk (y5 s hs)
  have hV : ¬VB m s md.dmem a := notIn_blk (y6 s hs (Nat.le_refl _))
  obtain ⟨r1, r2, -⟩ := hx.rowH hpre hms hs
  refine ⟨y1, hx.data a y2 hO hV, y3, by rw [r1, r2]; exact y4, fun i hi hc => ?_, fun i hi hsi hc => ?_⟩
  · by_cases hne : i = s
    · subst hne
      intro hin
      obtain ⟨j, hj, e⟩ := in_off' hin
      by_cases hO' : OBs m i md.dmem (ptrAt d' (vo m i) + BitVec.ofNat 64 j)
      · rw [← e] at hO'; exact hO hO'
      · have := hx.fresh j hj hO'
        rw [e, this] at y2
        exact absurd y2 (by decide)
    · obtain ⟨c1, c2, -⟩ := hx.hdrO hpre hms hs hi hne
      rw [c1] at hc
      rw [c1, c2]
      exact y5 i hi hc
  · obtain ⟨c1, c2, -⟩ := hx.hdrV hpre hms hs i
    rw [c1] at hc
    rw [c1, c2]
    exact y6 i hi (by omega_only [hsi]) hc

end

end

end X86.Pilot.LayoutOf
