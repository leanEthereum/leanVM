module

public import X86.Pilot.DRdS154a

/-!
# `round`: `reserve(0)` (167)

`rs2_pre`: `reserve(0)`'s precondition (it never grows); `rs2_frame`: the push and `reserve(0)` change only `Z2`,
keep data memory and the registry.
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K k : Nat} {m : MachineData}

theorem r2_geo (hpre : Pre K m) {d : MachineData} (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (rspOf d).toNat = (B m).toNat + 8 ∧ (Reserve.W d).toNat = (B m).toNat + 8 - (stack + 216) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hs : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨hs, ?_⟩
  unfold Reserve.W
  rw [toNat_below (by omega), hs]

/-- The walk's writes are in `Z2`. -/
theorem fr2 (hpre : Pre K m) {st : MachineState} {d : MachineData} (hR : R2 K m st.data d) :
    SameOutside st.data.dmem d.dmem (Z2 K m st.data.dmem) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hn := ms_nw hpre
  unfold NoWrap at hn
  refine hR.fr.mono fun q hq => ?_
  rcases hq with h | h | h
  · left
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [inRange_iff hn]
    omega
  · exact .inr (.inl h)
  · right; right; omega

/-- The messages' capacity and pointer words through the push. -/
theorem r2_hdr (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d : MachineData}
    (hR : R2 K m st.data d) {o : Nat} (ho : o + 8 ≤ 16) :
    word d.dmem (msOf m + BitVec.ofNat 64 o) = word st.data.dmem (msOf m + BitVec.ofNat 64 o) := by
  have hn := ms_nw hpre
  have hn16 : NoWrap (msOf m) 16 := hn.mono (by decide)
  refine wordR hn16 ho fun q hq => hR.fr q ?_
  have hq24 := inR_mono hq (show 16 ≤ 24 by decide)
  have hL := hA.h2.lay
  have o5 := outW2 hpre (layOut hL (i := 1) (j := 5) (by decide) rfl rfl hq24)
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  unfold NoWrap at hn
  rw [inRange_iff (by omega)] at hq
  rintro (h | h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact layOut hL (i := 1) (j := 10) (by decide) rfl rfl hq24 (slot_in hpre hA h)
  · omega

theorem r2_vals (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d : MachineData}
    (hR : R2 K m st.data d) :
    Reserve.selfOf d = msOf m ∧ Reserve.capOf d = capAt st.data.dmem (msOf m) ∧
      Reserve.ptrOf d = ptrAt st.data.dmem (msOf m) ∧ Reserve.osz 16 d = blkAt st.data.dmem (msOf m) 16 ∧
      Reserve.addOf d = 0 := by
  have hs : Reserve.selfOf d = msOf m := hR.rdi
  have h0 := r2_hdr hpre hA hR (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  have hc : Reserve.capOf d = capAt st.data.dmem (msOf m) := by unfold Reserve.capOf capAt; rw [hs, h0]
  refine ⟨hs, hc, by unfold Reserve.ptrOf ptrAt; rw [hs, r2_hdr hpre hA hR (by decide)],
    by unfold Reserve.osz blkAt; rw [hc], ?_⟩
  unfold Reserve.addOf; rw [hR.rsi]; rfl

theorem r2_ng (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d : MachineData}
    (hR : R2 K m st.data d) : ¬Reserve.grows d := by
  intro hg
  unfold Reserve.grows at hg
  rw [(r2_vals hpre hA hR).2.2.2.2] at hg
  exact Nat.not_lt_zero _ hg

/-- The registry through the push. -/
theorem r2_live (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d : MachineData}
    (hR : R2 K m st.data d) : ∀ q, live d.dmem q = live st.data.dmem q := fun q =>
  congrFun (live_congr fun i hi => fr2 hpre hR _
    (z2_ix hpre hA (i := 6) (by decide) (by decide) (by decide) rfl (inR_self base_nw hi))) q

/-- **`reserve(0)`'s precondition.** -/
theorem rs2_pre (hG : HdrG K) (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d : MachineData}
    (hR : R2 K m st.data d) : Reserve.PreNN 8 16 d := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r2_geo hpre hR.rsp
  obtain ⟨vs, vc, vp, vo, va⟩ := r2_vals hpre hA hR
  obtain ⟨hb, hbn, hroom, hlt, hs⟩ := slotG hpre hA
  have hv := hA.ms.vec
  have hL := hA.h2.lay
  have hW := hpre.rd.stk.wNw
  have hwnw : NoWrap (Reserve.W d) (stack + 224) := by unfold NoWrap at hW ⊢; rw [r2]; omega
  have hal := hpre.rd.al
  have hWm : Mapped st.data.dmem (W K m) (stack + K + 8) := (hL.fx (W K m, stack + K + 8) (by simp [Fx])).1
  have hsm : Mapped st.data.dmem (msOf m) 24 := (hL.fx (msOf m, 24) (by simp [Fx])).1
  have a15 := layAp hL (i := 1) (j := 5) (by decide) rfl rfl (by simp) (by simp)
  have hc0 : capAt st.data.dmem (msOf m) ≠ 0 := by omega
  have a510 := layAp hL (i := 5) (j := 10) (by decide) rfl rfl (by simp) (by rw [hb]; simp only; omega)
  rw [hb] at a510
  simp only at a15 a510
  refine ⟨⟨?_, by omega, by omega, ?_, hwnw, ?_, ?_, vs ▸ ms_nw hpre, ?_, ?_, fun h0 => ?_, ?_⟩, fun hg => ?_⟩
  · rw [vc]; exact hv.capOk
  · exact (part_ok hWm hW hR.kept (by rw [r2]; omega) (by rw [r2]; omega)).1
  · have := hpre.rd.stk.wG
    unfold Apart at this ⊢
    rw [r2]
    omega
  · rw [vs]; exact hsm.of_kept hR.kept
  · rw [vs]; exact hG m hpre _ (by simp [hdrs])
  · rw [vs]
    unfold Apart at a15 ⊢
    rw [r2]
    omega
  · rw [vc] at h0 ⊢
    rw [vp, vs]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
    refine ⟨o1, by rw [r2_live hpre hA hR]; exact o2, o3.of_kept hR.kept, o4, o5, ?_, o6⟩
    unfold Apart at a510 ⊢
    rw [r2]
    omega
  · exact hR.df.trans (hA.h2.cf.df.trans hpre.rd.stk.df)
  · exact absurd hg (r2_ng hpre hA hR)

/-- **The push and `reserve(0)`'s frame.** -/
theorem rs2_frame (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') :
    SameOutside st.data.dmem d'.dmem (Z2 K m st.data.dmem) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r2_geo hpre hR.rsp
  refine ((fr2 hpre hR).trans (hq.1 (r2_ng hpre hA hR)).2).mono fun q hq0 => ?_
  rcases hq0 with h | h
  · exact h
  · right; right
    rw [inRange_iff (by omega), r2] at h
    omega

/-- Data memory through the push and `reserve(0)`. -/
theorem rs2_kept (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') : Kept st.data.dmem d'.dmem := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r2_geo hpre hR.rsp
  obtain ⟨vs, vc, vp, vo, va⟩ := r2_vals hpre hA hR
  obtain ⟨hb, hbn, hroom, hlt, hs⟩ := slotG hpre hA
  intro q hq0
  have hq1 := hR.kept q hq0
  by_cases hin : InRange (ptrAt st.data.dmem (msOf m)) (blkAt st.data.dmem (msOf m) 16) q
  · have hin' : InRange (blkR st.data.dmem (msOf m) 16).1 (blkR st.data.dmem (msOf m) 16).2 q := hin
    have o5 := outW2 hpre (layOut hA.h2.lay (i := 10) (j := 5) (by decide) rfl rfl hin')
    rw [(hq.1 (r2_ng hpre hA hR)).2 q (by rw [inRange_iff (by omega), r2]; omega)]
    exact hq1
  · exact hq.2.2.2.1 q (by rw [vp, vo]; exact hin) hq1

end

end

end X86.Pilot.DRd.F1
