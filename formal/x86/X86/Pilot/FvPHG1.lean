module

public import X86.Pilot.FvPHMv3
public import X86.Pilot.FvPGOpGrow4

/-!
# `leanvm_fv_prove`'s guest: `grow_one` on the last group's vector, its precondition and frame

`gH`: `grow_one`'s precondition's facts at `w213`'s call (the vector's header in the groups' block, its buffer, both
not data memory at the entry). `gxH`: what it writes (`growPost`'s frame); `gxH_fresh`: those bytes but the window
and the registry not data memory at the entry; `gxH_wr`: each writable or not data memory, off the caller's words;
`gxH_frame`: no frame byte.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (w1_nat win_q2)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **`grow_one`'s writes** on the last group's vector. -/
def gxH (m : MachineData) (d1 d2 : MachineData) (n' : Nat) (q : BitVec 64) : Prop :=
  InRange (lastV m d1.dmem n') 16 q ∨
    InRange (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40) q ∨
    InRange (ptrAt d2.dmem (lastV m d1.dmem n')) (ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40) q ∨
    InRange base size q ∨ InRange (GrowOne.W d1) (stack + 216) q

/-- **`grow_one`'s precondition's facts** at `w213`'s call. -/
theorem gH (hpre : Pre K Kn M m) {d1 : MachineData} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    {n' : Nat} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64) (hc32 : capAt d1.dmem (lastV m d1.dmem n') < 2 ^ 32) :
    ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40 ≤ 2 ^ 63 - 8 ∧ stack + 216 ≤ (rspOf d1).toNat ∧
      (rspOf d1).toNat % 16 = 8 ∧ Mapped d1.dmem (GrowOne.W d1) (stack + 224) ∧
      NoWrap (GrowOne.W d1) (stack + 224) ∧ Apart (GrowOne.W d1) (stack + 224) base size ∧
      Mapped d1.dmem (lastV m d1.dmem n') 24 ∧ NoWrap (lastV m d1.dmem n') 24 ∧
      Apart (lastV m d1.dmem n') 24 base size ∧ Apart (lastV m d1.dmem n') 24 (GrowOne.W d1) (stack + 224) ∧
      (capAt d1.dmem (lastV m d1.dmem n') ≠ 0 → Apart (ptrAt d1.dmem (lastV m d1.dmem n'))
        (capAt d1.dmem (lastV m d1.dmem n') * 40) (GrowOne.W d1) (stack + 224)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  have hw1 := w1_nat hpre hsp1
  have hal := hpre.al
  have s := FvPPg.sub_win hpre hk1 (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have s0 := FvPPg.sub_win hpre (Kept.refl _) (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have hsp' : (rspOf d1).toNat = (rspOf m).toNat - 19664 := by rw [hsp1, g8]
  obtain ⟨hE, hle, hQ⟩ := last_g hS hh hn
  have hv := own_sub hE (o := 32 * n' + 8) (w := 24) (by dsimp only; omega) (by decide)
  rw [← lastV_eq] at hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  refine ⟨?_, by rw [hsp']; omega, by rw [hsp']; omega, s.1, s.2.1, s.2.2, v1, v2, v4,
    ByteVecKit.fresh_apart v3 v2 s0.1 (by decide) (by omega), fun h0 => ?_⟩
  · unfold ncap GrowAmortized.minNZ
    simp only [show (40 : Nat) ≠ 1 from by decide, show (40 : Nat) < 1025 from by decide, ite_false, ite_true]
    omega
  · obtain ⟨hQo, -⟩ := hQ h0
    exact ByteVecKit.fresh_apart (fun i hi => hQo.2.2.2.2.2.2 i hi) hQo.2.2.2.1 s0.1
      (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide)) (by omega)

omit [XHost] in
/-- **`grow_one`'s writes but the window and the registry**: not data memory at the entry. -/
theorem gxH_fresh {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hk1 : Kept m.dmem d1.dmem)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40)
      (ptrAt d2.dmem (lastV m d1.dmem n')) (ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40) 8)
    {q : BitVec 64} (h : InRange (lastV m d1.dmem n') 16 q ∨
      InRange (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40) q ∨
      InRange (ptrAt d2.dmem (lastV m d1.dmem n')) (ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40) q) :
    m.dmem.get? q = none := by
  obtain ⟨hE, hle, hQ⟩ := last_g hS hh hn
  have old : InRange (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40) q →
      m.dmem.get? q = none := fun h => by
    obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
    have h0 : capAt d1.dmem (lastV m d1.dmem n') ≠ 0 := fun e => by
      unfold blkAt at hj; rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hj; omega
    have hb : blkAt d1.dmem (lastV m d1.dmem n') 40 = capAt d1.dmem (lastV m d1.dmem n') * 40 := by
      unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact (hQ h0).1.2.2.2.2.2.2 j (by dsimp only; rw [← hb]; exact hj)
  rcases h with h | h | h
  · have hv := own_sub hE (o := 32 * n' + 8) (w := 16) (by dsimp only; omega) (by decide)
    rw [← lastV_eq] at hv
    obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
    exact hv.2.2.1 j hj
  · exact old h
  · obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
    by_cases hin : InRange (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40)
      (ptrAt d2.dmem (lastV m d1.dmem n') + BitVec.ofNat 64 j)
    · exact old hin
    · exact ByteVecKit.none_of_kept hk1 (hMv.2.2.2.2.2.2.1 j hj hin)

/-- **`grow_one`'s writes**: writable or not data memory at the entry, off the caller's words. -/
theorem gxH_wr (hpre : Pre K Kn M m) {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} {n' : Nat} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs)
    (hn : hs.length = n' + 1) (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40)
      (ptrAt d2.dmem (lastV m d1.dmem n')) (ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40) 8)
    {q : BitVec 64} (h : gxH m d1 d2 n' q) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw1 := w1_nat hpre hsp1
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  rcases h with h | h | h | h | h
  · exact FvPG.none_wr hpre (gxH_fresh hS hh hn hk1 hMv (.inl h))
  · exact FvPG.none_wr hpre (gxH_fresh hS hh hn hk1 hMv (.inr (.inl h)))
  · exact FvPG.none_wr hpre (gxH_fresh hS hh hn hk1 hMv (.inr (.inr h)))
  · refine ⟨.inl ⟨(base, size), by simp [wrL], h⟩, fun j hj e => ?_⟩
    have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    rw [e, inRange_iff hb, this] at h
    rw [n4] at n9
    omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1] at h
    exact win_q2 hpre (by rw [n4]; omega) (by omega)

/-- **No frame byte** is written by `grow_one`. -/
theorem gxH_frame (hpre : Pre K Kn M m) {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} {n' : Nat} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs)
    (hn : hs.length = n' + 1) (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (lastV m d1.dmem n')) (blkAt d1.dmem (lastV m d1.dmem n') 40)
      (ptrAt d2.dmem (lastV m d1.dmem n')) (ncap 40 (capAt d1.dmem (lastV m d1.dmem n')) * 40) 8)
    {o : Nat} (ho : o < 19608) : ¬gxH m d1 d2 n' (fa m o) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have fo := FvPNode.fa_nat hpre (o := o) (by omega)
  have hw1 := w1_nat hpre hsp1
  have hd0 : (m.dmem.get? (fa m o)).isSome := win_data hpre (by rw [fo, n4]; omega)
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  rintro (h | h | h | h | h)
  · rw [gxH_fresh hS hh hn hk1 hMv (.inl h)] at hd0; cases hd0
  · rw [gxH_fresh hS hh hn hk1 hMv (.inr (.inl h))] at hd0; cases hd0
  · rw [gxH_fresh hS hh hn hk1 hMv (.inr (.inr h))] at hd0; cases hd0
  · rw [inRange_iff hb, fo] at h
    rw [n4] at n9
    omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1, fo] at h
    omega

end

end

end X86.Pilot.FvPH
