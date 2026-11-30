module

public import X86.Pilot.LayoutOfMidPost7

/-!
# `cpu::layout::layout_of`: side `s` done (`msS`)

The calls' state after the `table_blocks` call on side `s`, from the state before and `TBX`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

/-- **Side `s` done.** -/
theorem msS {k : Nat} {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat}
    {st : MachineState} (h : TBc k m t d0 s st) {d' : DataMem} {ps : Nat → BitVec 64}
    (hx : TBX m st.data t s d' ps) : MS m t d0 (s + 1) d' := by
  have hms := h.ms
  have hs := h.s3
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2, -⟩ := hx.rowH hpre hms hs
  have hbS := bufS hms hs hx
  -- A `Vec<Block>` buffer other than side `s`'s: as before, data memory, off side `s`'s old one.
  have oth : ∀ j < 3, j ≠ s → capAt st.data.dmem (vo m j) ≠ 0 →
      Mapped st.data.dmem (ptrAt st.data.dmem (vo m j)) (capAt st.data.dmem (vo m j) * 80) ∧
      ∀ b < capAt st.data.dmem (vo m j) * 80, ¬OBs m s st.data.dmem (ptrAt st.data.dmem (vo m j) + BitVec.ofNat 64 b) :=
    fun j hj hne hc => by
      obtain ⟨-, -, -, b4⟩ := hms.buf j hj
      exact ⟨(b4 hc).2.2.1, hms.offO hs (b4 hc).2.2.2.1 fun hc' => hms.ap j hj s hs hne hc hc'⟩
  have apSO : ∀ j < 3, j ≠ s → capAt d' (vo m s) ≠ 0 → capAt d' (vo m j) ≠ 0 →
      Apart (ptrAt d' (vo m s)) (capAt d' (vo m s) * 80) (ptrAt d' (vo m j)) (capAt d' (vo m j) * 80) := by
    intro j hj hne hc hc'
    obtain ⟨c1, c2, -⟩ := hx.hdrO hpre hms hs hj hne
    rw [c1] at hc' ⊢
    rw [c2]
    exact apS hx hc (by omega_only [hc']) (oth j hj hne hc').1 (oth j hj hne hc').2
  refine ⟨hms.t6, by omega_only [hs], fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij hc hc' => ?_,
    fun i hi hsi => vvS hpre hms hs hx hi hsi, fun i hi j hj hsi hsj hij hc hc' => ?_,
    fun i hi j hj hsi hc hc' => ?_, rowS hpre hms hs hx, fun i hi hsi hc => ?_, fun j hj hc => ?_, ?_,
    fun q hq => hx.data q (hms.kp q hq) (hms.mOff hs hq).1 (hms.mOff hs hq).2,
    fun q hq => (hx.live q (hms.kp q hq) (hms.mOff hs hq).1 (hms.mOff hs hq).2).trans (hms.lv q hq), hms.k0⟩
  · by_cases hne : i = s
    · subst hne; rw [sideB_succ_eq]; exact sideS hpre htp h hx
    · exact sideO hpre hms hs hx hi hne
  · by_cases hne : i = s
    · subst hne; exact hbS
    · exact bufO hpre hms hs hx hi hne
  · by_cases hi' : i = s
    · subst hi'; exact apSO j hj (Ne.symm hij) hc hc'
    · by_cases hj' : j = s
      · subst hj'; exact apart_symm (apSO i hi hi' hc' hc)
      · obtain ⟨c1, c2, -⟩ := hx.hdrO hpre hms hs hi hi'
        obtain ⟨d1, d2, -⟩ := hx.hdrO hpre hms hs hj hj'
        rw [c1] at hc ⊢; rw [d1] at hc' ⊢; rw [c2, d2]
        exact hms.ap i hi j hj hij hc hc'
  · obtain ⟨c1, c2, -⟩ := hx.hdrV hpre hms hs i
    obtain ⟨d1, d2, -⟩ := hx.hdrV hpre hms hs j
    rw [c1] at hc ⊢; rw [d1] at hc' ⊢; rw [c2, d2]
    exact hms.vap i hi j hj (by omega_only [hsi]) (by omega_only [hsj]) hij hc hc'
  · obtain ⟨c1, c2, -⟩ := hx.hdrV hpre hms hs i
    rw [c1] at hc ⊢
    rw [c2]
    obtain ⟨-, -, o3, o4, -, -⟩ := (hms.vv i hi (by omega_only [hsi])).own hc
    by_cases hj' : j = s
    · subst hj'
      exact apart_symm (apS hx hc' (by omega_only [hc]) o3
        (hms.offO hs o4 fun hc'' => hms.vb i hi j hj (by omega_only [hsi]) hc hc''))
    · obtain ⟨d1, d2, -⟩ := hx.hdrO hpre hms hs hj hj'
      rw [d1] at hc' ⊢; rw [d2]
      exact hms.vb i hi j hj (by omega_only [hsi]) hc hc'
  · obtain ⟨c1, c2, -⟩ := hx.hdrV hpre hms hs i
    rw [c1] at hc ⊢
    rw [c2, r1, r2]
    exact hms.vr i hi (by omega_only [hsi]) hc
  · rw [r1, r2]
    have hr := hms.row
    by_cases hj' : j = s
    · subst hj'
      have hcr := hr.cap
      have hw := widths_pos hms.t6
      exact apart_symm (apS hx hc (by omega_only [hcr, hw]) hr.map (hms.offO hs hr.nw fun hc' => hms.rb j hj hc'))
    · obtain ⟨d1, d2, -⟩ := hx.hdrO hpre hms hs hj hj'
      rw [d1] at hc ⊢; rw [d2]
      exact hms.rb j hj hc
  · intro a ha
    have hm : (m.dmem.get? a).isSome := by
      cases e : m.dmem.get? a with
      | none => exact absurd (.inr (.inr (.inr e))) ha
      | some _ => rfl
    obtain ⟨hO, hV⟩ := hms.mOff hs hm
    refine (hx.keep a (hms.kp a hm) ?_ hO hV fun hg => ha (.inr (.inr (.inl hg)))).trans (hms.fr a ha)
    by_cases hW : InRange (W m) (wN + 8) a
    · refine .inr (.inr ?_)
      have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
      unfold NoWrap at hwn
      have hW' : ¬InRange (W m) wN a := fun h' => ha (.inr (.inl h'))
      rw [inRange_iff hwn] at hW
      rw [inRange_iff (by omega_only [hwn])] at hW'
      have hvT : (vo m s).toNat = (F m).toNat + (272 + 24 * s) := toNat_add_ofNat _ _ (by omega_only [g1, g4, hs])
      refine ⟨by omega_only [hW, hW', g0, g1, g3, g5], by omega_only [hW, hW', g0, g1, g3, g5], fun hin => ?_⟩
      rw [inRange_iff (by rw [hvT]; omega_only [g1, g4, hs]), hvT] at hin
      omega_only [hin, hW, hW', g0, g1, g3, g5, hs]
    · exact .inr (.inl hW)

end

end X86.Pilot.LayoutOf
