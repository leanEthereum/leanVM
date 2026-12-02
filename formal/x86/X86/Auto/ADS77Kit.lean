module

public import X86.Auto.ADSInvBase
public import X86.Pilot.ADKit

/-!
# `aggregate_deferred_claims`: the erased entry's stack window

`win_ads` is `At2H.callFresh`'s `AllocWin` for every step of the split that calls (outer ranges `OA`).
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Pilot.PushKit X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADDefs
  X86.Pilot.ADKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- The stack window is apart from `sums`' block. -/
theorem w_notXB (hpre : Pre K Kc m) {a : BitVec 64} (h : InRange (W K m) (stack + K + 8) a) : ¬XB m a := by
  intro hx
  have hs : (sBlk m).2 ≠ 0 := by
    intro h0
    have := hx
    unfold XB InRange at this
    rw [h0] at this
    omega
  have hA := Sep.ap hpre.wSep (i := 1) (j := 4) (by decide) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
    hs
  have hn := hpre.stk.wNw
  have hv := hpre.sVec.own
  have hc : capAt m.dmem (sv m) ≠ 0 := by
    intro h0
    apply hs
    show blkAt m.dmem (sv m) 16 = 0
    unfold blkAt
    simp [h0]
  have hb : blkAt m.dmem (sv m) 16 = capAt m.dmem (sv m) * 16 := by unfold blkAt; simp [hc]
  have hsn : NoWrap (sBlk m).1 (sBlk m).2 := by
    show NoWrap (ptrAt m.dmem (sv m)) (blkAt m.dmem (sv m) 16)
    rw [hb]
    exact (hv hc).2.2.2.1
  have hsn' := hsn
  unfold XB at hx
  unfold NoWrap at hn hsn'
  rw [inRange_iff hn] at h
  rw [inRange_iff hsn'] at hx
  have hA' : Apart (W K m) (stack + K + 8) (sBlk m).1 (sBlk m).2 := hA
  unfold Apart at hA'
  omega

/-- The erased entry's stack window is the entry's. -/
theorem e0_w (hpre : Pre K Kc m) {a : BitVec 64} (h : InRange (W K m) (stack + K + 8) a) :
    (E0 m).dmem.get? a = m.dmem.get? a := eraseM_out (w_notXB hpre h)

/-- **The callees' window and the frame at the erased entry** (`At2H.callFresh`'s `AllocWin`). -/
theorem win_ads (hpre : Pre K Kc m) : AllocWin (E0 m) 800 Kc := by
  have hs := hpre.stk.sp
  have hk := hpre.kLo
  have hn := hpre.stk.wNw
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hs
  have hb : (winBase (E0 m) 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) :=
    toNat_below (by show stack + Kc + 800 ≤ (rspOf m).toNat; omega)
  have hw : Within (winBase (E0 m) 800 Kc) (stack + Kc + 800 + 8) (W K m) (stack + K + 8) := by
    unfold Within
    omega
  refine ⟨by show stack + Kc + 800 ≤ (rspOf m).toNat; omega, fun i hi => ?_,
    nowrap_within hw hn, apart_within hw hpre.stk.wG, hpre.df⟩
  have hin : InRange (W K m) (stack + K + 8) (winBase (E0 m) 800 Kc + BitVec.ofNat 64 i) := by
    unfold NoWrap at hn
    rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e0_w hpre hin]
  have hmap := mapped_within (d := m.dmem) hw hn hpre.stk.wMap
  have hnw := nowrap_within hw hn
  exact hmap i (by omega)

end

end

end X86.Auto.ADS
