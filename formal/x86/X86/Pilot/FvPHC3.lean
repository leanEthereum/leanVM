module

public import X86.Pilot.FvPHC2

/-!
# `leanvm_fv_prove`'s guest: a new group's `malloc`, its frame

`hprot2`: the loop's words but the copy at 24 (`w264` saves R11 there). `hl_fw2`: `HL` and `HS` through a walk's
writes off them. `malPre`: `malloc`'s precondition at a call from the frame. `malX`: `malloc`'s writes miss the frame
and the blocks owned since the entry, and are writable or not data memory at the entry.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW offL offL_spec fw_word fw_wordN fw_ne fw_data fa_eq prot)
open X86.Pilot.ADCallees (InAny)

@[expose] public section

/-- The loop's words but the copy at 24, as region 0's ranges. -/
def hprot2 : List (Nat × Nat) := prot ++ [(6400, 6424)]

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **`HL` and `HS` through a walk's writes** off the loop's words but 24. -/
theorem hl_fw2 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {F : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : HL m j hd ops l hs rest d) (hS : HS m d F) {lim : List (Nat × Nat × Nat)}
    (hs' : SameOutside d d' (FW m lim)) (hl : offL hprot2 lim = true) (hk : Kept d d') :
    HL m j hd ops l hs rest d' ∧ HS m d' F := by
  have hl8 : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := fun p hp =>
    ⟨(offL_spec hl p hp).1, (offL_spec hl p hp).2.1⟩
  have mp : ∀ r ∈ prot, r ∈ hprot2 := fun r hr => List.mem_append_left _ hr
  have mh : ((6400, 6424) : Nat × Nat) ∈ hprot2 := List.mem_append_right _ (List.mem_singleton_self _)
  have m8 := mp _ (by simp [prot] : ((496, 520) : Nat × Nat) ∈ prot)
  have hK : KeepF m d d' := by
    refine ⟨fun q hq => hs' q fun h => ?_, fw_word hpre hs' hl m8 (o := 480) (by decide) (by decide) (by decide),
      fw_word hpre hs' hl m8 (o := 488) (by decide) (by decide) (by decide),
      fw_word hpre hs' hl mh (o := 6384) (by decide) (by decide) (by decide),
      fw_word hpre hs' hl mh (o := 6392) (by decide) (by decide) (by decide),
      fw_word hpre hs' hl mh (o := 6400) (by decide) (by decide) (by decide),
      congrFun (live_congr fun j hj => hs' (base + BitVec.ofNat 64 j) fun hq => (fw_data hpre hq hl8).2 j hj rfl), hk⟩
    have := (fw_data hpre h hl8).1
    rw [hq] at this
    cases this
  obtain ⟨hS', hh', -⟩ := HS.keep hS h.hints hK
  obtain ⟨hw, h112, h104⟩ := h.hd
  refine ⟨⟨h.run, h.lt, ⟨hw.keep hs' fun p hp' j hj hq => ?_, ?_, ?_⟩,
    FvPG.OpsAt.keep h.ops hs' (fun j hj hq => ?_) (fun hc0 j hj hq => ?_) hK.lv hk, hh'⟩, hS'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact fw_ne hpre hq hl (mp _ (by simp [prot])) (r := (48, 56)) (j := 32 + j) (by omega) (by omega) (by omega)
        (fa_eq m 32 j)
    · exact fw_ne hpre hq hl (mp _ (by simp [prot])) (r := (64, 72)) (j := 48 + j) (by omega) (by omega) (by omega)
        (fa_eq m 48 j)
    · exact fw_ne hpre hq hl (mp _ (by simp [prot])) (r := (104, 112)) (j := 88 + j) (by omega) (by omega)
        (by omega) (fa_eq m 88 j)
    · exact fw_ne hpre hq hl (mp _ (by simp [prot])) (r := (272, 280)) (j := 256 + j) (by omega) (by omega)
        (by omega) (fa_eq m 256 j)
    · exact fw_ne hpre hq hl (mp _ (by simp [prot])) (r := (280, 288)) (j := 264 + j) (by omega) (by omega)
        (by omega) (fa_eq m 264 j)
  · exact (fw_wordN hpre hs' hl (mp _ (by simp [prot])) (r := (128, 132)) (o := 112) (by decide) (by decide)
      (by decide)).trans h112
  · exact (fw_wordN hpre hs' hl (mp _ (by simp [prot])) (r := (120, 124)) (o := 104) (by decide) (by decide)
      (by decide)).trans h104
  · exact fw_ne hpre hq hl m8 (j := 480 + j) (by omega) (by omega) (by omega) (FvPNode.fa_add m 480 j)
  · have := (ops_own hS h.ops hc0).2.2.2.2.2.2 j hj
    have hd0 := (fw_data hpre hq hl8).1
    rw [this] at hd0
    cases hd0

/-- `malloc`'s window from the call slot `G m - 8`, as a number. -/
theorem win_nat (hpre : Pre K Kn M m) {d1 : MachineData} (hsp1 : rspOf d1 = G m - 8#64) :
    (win d1).toNat = (rspOf m).toNat - 19664 - stack := by
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have g8 := FvPNode.g8_nat hpre
  unfold win
  rw [hsp1, toNat_below (by rw [g8]; omega), g8]

/-- **`malloc`'s precondition** at a call from the frame. -/
theorem malPre (hpre : Pre K Kn M m) {d1 : MachineData} (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hdf : d1.df = false) : MallocPre d1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  have hw := win_nat hpre hsp1
  have s := FvPPg.sub_win hpre hk1 (w := win d1) (k := stack + 8) (by rw [hw, n4]; omega) (by rw [hw]; omega)
  exact ⟨by rw [hsp1, g8]; omega, s.1, s.2.1, s.2.2, hdf⟩

/-- **`malloc`'s writes** (the block `R`, fresh before the call, the registry, the window): off the frame, writable
or not data memory at the entry, off the caller's words. -/
theorem malX (hpre : Pre K Kn M m) {d1 : MachineData} (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    {R : BitVec 64} {n : Nat} (hR : ∀ i < n, d1.dmem.get? (R + BitVec.ofNat 64 i) = none) :
    (∀ q, InRange R n q ∨ InRange base size q ∨ InRange (win d1) stack q →
      (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j) ∧
    (∀ o, o < 19608 → ¬(InRange R n (fa m o) ∨ InRange base size (fa m o) ∨ InRange (win d1) stack (fa m o))) ∧
    (∀ i < n, m.dmem.get? (R + BitVec.ofNat 64 i) = none) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw := win_nat hpre hsp1
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  have hRm : ∀ i < n, m.dmem.get? (R + BitVec.ofNat 64 i) = none := fun i hi => by
    cases e : m.dmem.get? (R + BitVec.ofNat 64 i) with
    | none => rfl
    | some x =>
      have := hk1 _ (by rw [e]; rfl)
      rw [hR i hi] at this
      cases this
  refine ⟨fun q hq => ?_, fun o ho => ?_, hRm⟩
  · rcases hq with h | h | h
    · obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
      exact FvPG.none_wr hpre (hRm j hj)
    · refine ⟨.inl ⟨(base, size), by simp [wrL], h⟩, fun j hj e => ?_⟩
      have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
      have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
        (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
      rw [e, inRange_iff hb, this] at h
      rw [n4] at n9
      omega
    · rw [inRange_iff (by rw [hw]; omega), hw] at h
      exact FvPG.win_q2 hpre (by rw [n4]; omega) (by omega)
  · have fo := FvPNode.fa_nat hpre (o := o) (by omega)
    have hd0 : (m.dmem.get? (fa m o)).isSome := win_data hpre (by rw [fo, n4]; omega)
    rintro (h | h | h)
    · exact ByteVecKit.fresh_not hRm hd0 h
    · rw [inRange_iff hb, fo] at h
      rw [n4] at n9
      omega
    · rw [inRange_iff (by rw [hw]; omega), hw, fo] at h
      omega

end

end

end X86.Pilot.FvPH
