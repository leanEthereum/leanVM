module

public import X86.Auto.ADSInvBase
public import X86.Auto.Outer
public import X86.Pilot.ADKit

/-!
# `aggregate_deferred_claims`, step `c458`: what `round`'s call needs of the cut

The frame's numbers, the callees' window over the erased entry, and the cut's footprint as the entry's classic
frame (`SameOutside` outside the writable ranges).
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split
open X86.Sym
open X86.Pilot.ADKit (wsep wr_nw geo)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- A frame cell as a number. -/
theorem fa_nat (hpre : Pre K Kc m) {o : Nat} (ho : o ≤ 792) : (fa m o).toNat = (rspOf m).toNat - 792 + o := by
  obtain ⟨h1, h2, -⟩ := geo hpre
  unfold fa
  exact toNat_below_add (by omega) ho

/-- A part of the frame is inside the window. -/
theorem fa_win (hpre : Pre K Kc m) {o n : Nat} (hn : o + n ≤ 792) :
    (W K m).toNat ≤ (fa m o).toNat ∧ (fa m o).toNat + n ≤ (rspOf m).toNat + 8 := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  rw [fa_nat hpre (by omega)]
  omega

/-- The callees' window below the frame, over the erased entry. -/
theorem allocWin458 (hpre : Pre K Kc m) : AllocWin (E0 m) 800 Kc := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hW := hpre.stk
  have hwn := hW.wNw
  have hg := hW.wG
  unfold NoWrap at hwn
  unfold Apart at hg
  have eb : (winBase (E0 m) 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) := by
    unfold winBase
    exact toNat_below (x := rspOf m) (by omega)
  have notX : ∀ q, InRange (W K m) (stack + K + 8) q → ¬XB m q := by
    intro q hq hx
    have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold XB InRange at hx; rw [e] at hx; omega
    obtain ⟨a1, -⟩ := wsep hpre h0
    have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
    unfold Apart at a1
    unfold NoWrap at hsn
    unfold XB at hx
    rw [inRange_iff hsn] at hx
    rw [inRange_iff hwn] at hq
    omega
  refine ⟨show stack + Kc + 800 ≤ (rspOf m).toNat by omega, fun i hi => ?_, ?_, ?_, ?_⟩
  · have hlt : (winBase (E0 m) 800 Kc).toNat + i < 2 ^ 64 := by omega
    have ea := addr_eq (a := winBase (E0 m) 800 Kc) (b := W K m) (i := i) (j := i + (K - Kc - 800)) (by
      omega) hlt
    have hq : InRange (W K m) (stack + K + 8) (winBase (E0 m) 800 Kc + BitVec.ofNat 64 i) := by
      rw [inRange_iff hwn, ea, toNat_add_ofNat _ _ (by omega)]
      omega
    rw [show (E0 m).dmem.get? (winBase (E0 m) 800 Kc + BitVec.ofNat 64 i) = m.dmem.get? _ from
      eraseM_out (notX _ hq), ea]
    exact hW.wMap _ (by omega)
  · unfold NoWrap
    rw [eb]
    omega_only [h1, h2, h3, hwn, hw]
  · unfold Apart
    rw [eb]
    omega_only [h1, h2, h3, hg, hwn, hw]
  · exact hW.df

/-- **The cut's footprint as the entry's classic frame**: every byte outside the writable ranges and not data
memory at the entry is as it was. -/
theorem fr_of_foot (hpre : Pre K Kc m) {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 m) J) {d : DataMem}
    (hf : SameOutside (E0 m).dmem d (Foot (E0 m) 800 (OA Kc m ++ J) [(sv m, 24)])) :
    SameOutside m.dmem d (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) := by
  have hw := allocWin458 hpre
  obtain ⟨h1, h2, h3, hwK, -⟩ := geo hpre
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  intro q hq
  have hnX : ¬XB m q := fun hx => hq (.inl ⟨sBlk m, by simp [wrL], hx⟩)
  have hm : m.dmem.get? q ≠ none := fun e => hq (.inr e)
  rw [← eraseM_out hnX]
  refine hf q fun hF => ?_
  rcases foot_allocO hw hF with h | h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
  · refine hq (.inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩)
    have hb := hw.nw
    unfold NoWrap at hb
    have h := (inRange_iff (x := winBase (E0 m) 800 Kc) (n := stack + Kc + 800) (by omega_only [hb])).mp h
    rw [inRange_iff hwn]
    have eb : (winBase (E0 m) 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) := by
      unfold winBase
      exact toNat_below (x := rspOf m) (by omega_only [h1, h2])
    omega_only [eb, h, h1, h2, hwK]
  · exact hq (.inl ⟨(base, size), by simp [wrL], h⟩)
  · have h1' := hJ.2 o ho
    have h0 := hJ.1 o ho 0 (by rw [h1']; omega)
    rw [BitVec.add_zero] at h0
    rw [h1'] at h
    have : q = o.1 := by unfold InRange at h; bv_omega
    subst this
    rw [eraseM_get] at h0
    split at h0
    · exact hnX ‹_›
    · exact hm h0
  · simp only [List.mem_singleton] at ho
    subst ho
    exact hq (.inl ⟨(sv m, 24), by simp [wrL], h⟩)

end

end

end X86.Auto.ADS
