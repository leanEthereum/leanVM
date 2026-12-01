module

public import X86.Pilot.DRdS154b

/-!
# `round`: the cut after `reserve(0)` (167)

`rs2_post`: from 154, the push's writes (`R2`) and `reserve(0)`'s postcondition, `A167`: the messages pushed, the
rest as at 154.
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K k : Nat} {m : MachineData}

/-- A byte out of the stack window, through `reserve(0)`. -/
theorem r2_rwK (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') {q : BitVec 64}
    (hq0 : q.toNat < (W K m).toNat ∨ (B m).toNat + 160 ≤ q.toNat) : d'.dmem.get? q = d.dmem.get? q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r2_geo hpre hR.rsp
  exact (hq.1 (r2_ng hpre hA hR)).2 q (by rw [inRange_iff (by omega), r2]; omega)

/-- The messages' header bytes through `reserve(0)`. -/
theorem r2_hdrK (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') {q : BitVec 64} (hin : InRange (msOf m) 24 q) :
    d'.dmem.get? q = d.dmem.get? q :=
  r2_rwK hpre hA hR hq (outW2 hpre (layOut hA.h2.lay (i := 1) (j := 5) (by decide) rfl rfl hin))

/-- The messages' block bytes through `reserve(0)`. -/
theorem r2_blkK (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') {q : BitVec 64}
    (hin : InRange (blkR st.data.dmem (msOf m) 16).1 (blkR st.data.dmem (msOf m) 16).2 q) :
    d'.dmem.get? q = d.dmem.get? q :=
  r2_rwK hpre hA hR hq (outW2 hpre (layOut hA.h2.lay (i := 10) (j := 5) (by decide) rfl rfl hin))

/-- The messages pushed. -/
theorem rs2_ms (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {d d' : MachineData}
    (hR : R2 K m st.data d) (hq : Reserve.Post 8 16 d d') : MsDone m d'.dmem := by
  obtain ⟨hb, hbn, hroom, hlt, hs⟩ := slotG hpre hA
  have hv := hA.ms.vec
  have hn := ms_nw hpre
  have hZ := rs2_frame hpre hA hR hq
  have hw : ∀ o, o + 8 ≤ 24 → word d'.dmem (msOf m + BitVec.ofNat 64 o) = word d.dmem (msOf m + BitVec.ofNat 64 o) :=
    fun o ho => wordR hn ho fun _ hin => r2_hdrK hpre hA hR hq hin
  have h0 := (hw 0 (by decide)).trans (r2_hdr hpre hA hR (by decide))
  rw [BitVec.add_zero] at h0
  have hp : ptrAt d'.dmem (msOf m) = ptrAt st.data.dmem (msOf m) :=
    (hw 8 (by decide)).trans (r2_hdr hpre hA hR (by decide))
  have hc : capAt d'.dmem (msOf m) = capAt st.data.dmem (msOf m) := by unfold capAt; rw [h0]
  have hl : lenAt d'.dmem (msOf m) = lenAt st.data.dmem (msOf m) + 2 := by
    unfold lenAt; rw [hw 16 (by decide)]; exact hR.len
  have hc0 : capAt st.data.dmem (msOf m) ≠ 0 := by omega
  have hlive : ∀ q, live d'.dmem q = live st.data.dmem q :=
    fun q => ((hq.1 (r2_ng hpre hA hR)).1 q).trans (r2_live hpre hA hR q)
  have hk := rs2_kept hpre hA hR hq
  refine ⟨⟨by rw [hl, hc]; exact hroom, by rw [hc]; exact hv.capOk, fun h0' => ?_⟩, ?_⟩
  · rw [hc] at h0' ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0'
    exact ⟨o1, by rw [hlive]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · show elV d'.dmem (ptrAt d'.dmem (msOf m)) (lenAt d'.dmem (msOf m)) = _
    rw [hl, hp, elV_two]
    have hpn : (ptrAt st.data.dmem (msOf m)).toNat + capAt st.data.dmem (msOf m) * 16 ≤ 2 ^ 64 := hbn
    have hel : elV d'.dmem (ptrAt st.data.dmem (msOf m)) (lenAt st.data.dmem (msOf m)) = vecV m.dmem (msOf m) := by
      rw [← hA.ms.els]
      refine elV_shift fun i hi => hZ _ ?_
      have hin : InRange (blkR st.data.dmem (msOf m) 16).1 (blkR st.data.dmem (msOf m) 16).2
          (ptrAt st.data.dmem (msOf m) + BitVec.ofNat 64 i) := by
        rw [hb]; exact inR_self hpn (by omega)
      have o5 := outW2 hpre (layOut hA.h2.lay (i := 10) (j := 5) (by decide) rfl rfl hin)
      rintro (h | h | h)
      · exact layOut hA.h2.lay (i := 10) (j := 1) (by decide) rfl rfl hin h
      · rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega)] at h
        omega
      · omega
    have hsl : ∀ o, o + 8 ≤ 32 → word d'.dmem (slot m st.data.dmem + BitVec.ofNat 64 o) =
        word d.dmem (slot m st.data.dmem + BitVec.ofNat 64 o) := fun o ho =>
      wordR (by unfold NoWrap; rw [hs]; omega) ho fun _ hin => r2_blkK hpre hA hR hq (slot_in hpre hA hin)
    have e0 : ptrAt st.data.dmem (msOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (msOf m)) =
        slot m st.data.dmem := rfl
    have e1 : ptrAt st.data.dmem (msOf m) + BitVec.ofNat 64 (16 * (lenAt st.data.dmem (msOf m) + 1)) =
        slot m st.data.dmem + BitVec.ofNat 64 16 := by
      unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    have e24 : slot m st.data.dmem + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 =
        slot m st.data.dmem + BitVec.ofNat 64 24 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have s0 := hsl 0 (by decide)
    rw [BitVec.add_zero] at s0
    rw [hel, e0, e1]
    unfold word128
    rw [e24, s0, hsl 8 (by decide), hsl 16 (by decide), hsl 24 (by decide), hR.s0, hR.s8, hR.s16, hR.s24]
    have p1 : ∀ x : V, ADModel.hi x ++ ADModel.lo x = x := pair_hi_lo
    rw [p1, p1]

end

end

end X86.Pilot.DRd.F1
