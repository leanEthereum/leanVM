module

public import X86.Pilot.LayoutOfMidPost6

/-!
# `cpu::layout::layout_of`: the calls' state after a `table_blocks` call

A pending `Vec<Vec<Coord>>` (`vvS`) and the row (`rowS`) through the call; then the whole state with side `s` done
(`msS`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

section
variable {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}

/-- **A pending `Vec<Vec<Coord>>`** through the call. -/
theorem vvS (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat} (hi : i < 3)
    (hsi : s + 1 ≤ i) : VVY d0 d' (YM m (s + 1) d') (hv m i) (css m t i) := by
  have hv0 := hms.vv i hi (by omega_only [hsi])
  obtain ⟨c1, c2, c3⟩ := hx.hdrV hpre hms hs i
  refine ⟨c3.trans hv0.len, by rw [c1]; exact hv0.le, by rw [c1]; exact hv0.c63, fun hc => ?_, fun k hk => ?_⟩
  · rw [c1] at hc
    rw [c1, c2]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv0.own hc
    have hK := vvKeep hms hs hx hi (by omega_only [hsi]) hc
    have hO := hms.offO hs o4 fun hc' => hms.vb i hi s hs (by omega_only [hsi]) hc hc'
    have hV := hms.offV hs o4 fun hc' =>
      hms.vap i hi s hs (by omega_only [hsi]) (Nat.le_refl _) (by omega_only [hsi]) hc hc'
    have h0 := o3 0 (by omega_only [hc])
    have h1 := hO 0 (by omega_only [hc])
    have h2 := hV 0 (by omega_only [hc])
    rw [BitVec.add_zero] at h0 h1 h2
    refine ⟨o1, (hx.live _ h0 h1 h2).trans o2, fun b hb => by rw [hK b hb]; exact o3 b hb, o4, o5, o6⟩
  · rw [c2]
    have hel := hv0.el k hk
    have hl := hv0.le
    have hlen := hv0.len
    have hc : capAt md.dmem (hv m i) ≠ 0 := by omega_only [hk, hl]
    have hK := vvKeep hms hs hx hi (by omega_only [hsi]) hc
    have we : ∀ o, o + 8 ≤ 24 → word d' (ptrAt md.dmem (hv m i) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) =
        word md.dmem (ptrAt md.dmem (hv m i) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) := fun o ho =>
      word_congr fun b hb => by simp only [off2]; exact hK _ (by omega_only [hk, hl, ho, hb])
    have w0 := we 0 (by omega_only [])
    rw [BitVec.add_zero] at w0
    have w8 := we 8 (by omega_only [])
    have w16 := we 16 (by omega_only [])
    exact ⟨w0.trans hel.cap, w16.trans hel.len, hel.l63, by rw [w8]; exact hel.nw,
      fun j hj => by rw [w8]; exact ym_succ hpre hms hs hx (hel.y j hj),
      fun j hj => by
        rw [w8]
        exact coord_succ hpre hms hs hx (hel.c j hj) fun b hb => by rw [off2]; exact hel.y _ (by omega_only [hj, hb])⟩

/-- **The row** through the call. -/
theorem rowS (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) :
    RowAt m t d0 d' := by
  obtain ⟨r1, r2, r3⟩ := hx.rowH hpre hms hs
  have hr := hms.row
  have hK := rowKeep hms hs hx
  have hO := hms.offO hs hr.nw fun hc => hms.rb s hs hc
  have hV := hms.offV hs hr.nw fun hc => apart_symm (hms.vr s hs (Nat.le_refl _) hc)
  have hc := hr.cap
  have hw := widths_pos hms.t6
  have h0 := hr.map 0 (by omega_only [hc, hw])
  have h1 := hO 0 (by omega_only [hc, hw])
  have h2 := hV 0 (by omega_only [hc, hw])
  rw [BitVec.add_zero] at h0 h1 h2
  have hmap : Mapped d' (rowP m md.dmem) (rowC m md.dmem * 8) := fun b hb => by rw [hK b hb]; exact hr.map b hb
  refine ⟨r3.trans hr.len, by rw [r2]; exact hr.cap, by rw [r2]; exact hr.c63, by rw [r1]; exact hr.ne,
    by rw [r1, r2]; exact hr.nw, by rw [r1, r2]; exact hr.f0, by rw [r1, r2]; exact hmap,
    by rw [r1, r2]; exact hr.rg, by rw [r1, r2, hx.live _ h0 h1 h2]; exact hr.lv, fun i hi => ?_⟩
  have e : word d' (rowP m md.dmem + BitVec.ofNat 64 (8 * i)) =
      word md.dmem (rowP m md.dmem + BitVec.ofNat 64 (8 * i)) :=
    word_congr fun b hb => by rw [off2]; exact hK _ (by omega_only [hi, hb, hc])
  rw [r1, e]
  exact hr.val i hi

end

end

end X86.Pilot.LayoutOf
