module

public import X86.Pilot.FvPHC10

/-!
# `leanvm_fv_prove`'s guest: back from `grow_one` on the groups' vector (to 296)

`gxG_frame`: no frame byte but the header's capacity and pointer is written. `gxG_rb`: nor any byte of the blocks but
the groups' buffer. `post296`: `grow_one`'s contract (`growPost`, `MvG`, `hs_moveG`) gives `A296`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW w1_nat)
open X86.Pilot.FvPHCWalks

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **No frame byte** but the header's capacity and pointer is written by `grow_one`. -/
theorem gxG_frame (hpre : Pre K Kn M m) {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs)
    (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32)
      (ptrAt d2.dmem (fa m 6384)) (ncap 32 (capAt d1.dmem (fa m 6384)) * 32) 8)
    {o : Nat} (ho : o < 19608) (ho' : o < 6384 ∨ 6400 ≤ o) : ¬gxG m d1 d2 (fa m o) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have fo := FvPNode.fa_nat hpre (o := o) (by omega)
  have f := FvPNode.fa_nat hpre (o := 6384) (by omega)
  have hw1 := w1_nat hpre hsp1
  have hd0 : (m.dmem.get? (fa m o)).isSome := frD hpre ho
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  rintro (h | h | h | h | h)
  · rw [inRange_iff (by rw [f]; omega), fo, f] at h
    omega
  · rw [gxG_fresh hS hh hk1 hMv (.inl h)] at hd0; cases hd0
  · rw [gxG_fresh hS hh hk1 hMv (.inr h)] at hd0; cases hd0
  · rw [inRange_iff hb, fo] at h
    rw [n4] at n9
    omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1, fo] at h
    omega

/-- **No byte of the blocks but the groups' buffer** is written by `grow_one`. -/
theorem gxG_rb (hpre : Pre K Kn M m) {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs)
    (hM : MvG m d1.dmem d2.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hc : capAt d2.dmem (fa m 6384) = ncap 32 (capAt d1.dmem (fa m 6384))) :
    ∀ b ∈ RbG m d1.dmem hs.length F, ∀ i < b.2, ¬gxG m d1 d2 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hoR, hRy, -, -, hout⟩ := rest_ofG hS hh hM
  intro b hb i hi
  have ho := hoR b hb
  rintro (h | h | h | h | h)
  · have := gxG_data hpre hsp1 (.inl h)
    rw [ho.2.2.2.2.2.2 i hi] at this
    cases this
  · exact hout b hb i hi h
  · rw [← hc] at h
    exact not_inRange_of_apart (hRy b hb).2 ho.2.2.2.1 hM.mv.2.1 hi h
  · exact not_inRange_of_apart ho.2.2.2.2.1 ho.2.2.2.1 base_nw hi h
  · have := gxG_data hpre hsp1 (.inr h)
    rw [ho.2.2.2.2.2.2 i hi] at this
    cases this

end

end

end X86.Pilot.FvPH
