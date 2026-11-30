module

public import X86.Pilot.RdStrStore

/-!
# `bytes::Reader::string`: the store's memory

`storeMem`: the length bumped at the header and byte `i` at the slot, with writes `Z` within `out`: the vector against
the entry, its `i + 1` bytes the slice's, all ASCII, `self` advanced, the frame.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel]

/-- **The store's writes**: the length, byte `i`, `Z` within `out`. -/
theorem storeMem {m : MachineData} (hpre : Pre m) {i : Nat} {d d' : DataMem} (hM : SM m i d)
    (hr : i < capAt d (hv m)) (hasc : byteAt m i < 128) {Z : BitVec 64 → Prop}
    (hZ : ∀ q, Z q → InRange (outOf m) 24 q)
    (hf : SameOutside d d' fun q => InRange (B m + BitVec.ofNat 64 24) 8 q ∨ Z q ∨ InRange (sl d m i) 1 q)
    (hk : Kept d d') (hlen : lenAt d' (hv m) = i + 1) (hbyte : (d'.get? (sl d m i)).getD 0 = byteAt m i) :
    VecRel m.dmem d' (hv m) 1 1 0 ∧ bytesOf d' (ptrAt d' (hv m)) (i + 1) = bytesOf m.dmem (p0Of m) (i + 1) ∧
      (∀ b ∈ bytesOf m.dmem (p0Of m) (i + 1), b < 128) ∧
      word d' (selfOf m) = word d (selfOf m) ∧
      word d' (selfOf m + BitVec.ofNat 64 8) = word d (selfOf m + BitVec.ofNat 64 8) ∧
      SameOutside m.dmem d' (fun q => (InRange (selfOf m) 16 q ∨ InRange base size q ∨
        InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none) ∨ Z q) ∧
      word d' (hv m) = word d (hv m) ∧ ptrAt d' (hv m) = ptrAt d (hv m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := B_ok hpre (Kept.refl m.dmem)
  obtain ⟨-, slN, -, -, hs, hpN⟩ := sl_ok hpre hM hr
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, -⟩ := hM.vr.vec.own hc
  have hblk : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) q :=
    blk_not hM
  have hslin : ∀ q, InRange (sl d m i) 1 q → InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) q := fun q hq => by
    rw [inRange_iff (by omega_only [hs, hpN, hr]), hs] at hq
    rw [inRange_iff hpN]
    omega_only [hq, hr]
  have hvn := hv_nat hpre
  have oW := hpre.oW
  have oN := hpre.oN
  have oG := hpre.oG
  unfold Apart at oW oG
  unfold NoWrap at oN
  have g := wG hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  -- A byte of data memory at the entry, apart from the length's word and `out`.
  have keep : ∀ q, (m.dmem.get? q).isSome → ¬InRange (B m + BitVec.ofNat 64 24) 8 q →
      ¬InRange (outOf m) 24 q → d'.get? q = d.get? q := fun q hq h1 h2 =>
    hf q fun h => by
      rcases h with h | h | h
      · exact h1 h
      · exact h2 (hZ q h)
      · exact hblk hq (hslin q h)
  have e24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW])
  have hhdr : ∀ o, o + 8 ≤ 16 → word d' (hv m + BitVec.ofNat 64 o) = word d (hv m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have e : (hv m + BitVec.ofNat 64 (o + j)).toNat = (hv m).toNat + (o + j) :=
        toNat_add_ofNat _ _ (by omega_only [hvn, h0, w0, hW, ho, hj])
      refine keep _ ?_ ?_ ?_
      · rw [show hv m + BitVec.ofNat 64 (o + j) = B m + BitVec.ofNat 64 (8 + (o + j)) by
          unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact hBm0 _ (by omega_only [ho, hj])
      · rw [inRange_iff (by rw [e24]; omega_only [hB, h0, w0, hW]), e24, e]
        omega_only [hvn, hB, h0, ho, hj]
      · rw [inRange_iff oN, e]
        omega_only [oW, hvn, hW, h0, ho, hj]
  have hc0 : word d' (hv m) = word d (hv m) := by have := hhdr 0 (by decide); rwa [add_ofNat_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhdr 8 (by decide)
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun j hj hq => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [b0, hj])
    rcases hq with hq | hq | hq
    · rw [inRange_iff (by rw [e24]; omega_only [hB, h0, w0, hW]), e24, e] at hq
      omega_only [hq, g, hB, hW, h0, hj]
    · have := hZ _ hq
      rw [inRange_iff oN, e] at this
      omega_only [this, oG, hj]
    · have := hslin _ hq
      unfold Apart at o5
      rw [inRange_iff hpN, e] at this
      omega_only [this, o5, hj]
  have hself : ∀ o, o + 8 ≤ 16 → word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by
      have sN := hpre.sN
      have sW := hpre.sW
      have so := hpre.so
      unfold NoWrap at sN
      unfold Apart at sW so
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have e : (selfOf m + BitVec.ofNat 64 (o + j)).toNat = (selfOf m).toNat + (o + j) :=
        toNat_add_ofNat _ _ (by omega_only [sN, ho, hj])
      refine keep _ (hpre.sM _ (by omega_only [ho, hj])) ?_ ?_
      · rw [inRange_iff (by rw [e24]; omega_only [hB, h0, w0, hW]), e24, e]
        omega_only [sW, hB, hW, h0, ho, hj]
      · rw [inRange_iff oN, e]
        omega_only [so, ho, hj]
  have hs0 := hself 0 (by decide)
  rw [add_ofNat_zero] at hs0
  refine ⟨hM.vr.keep hc0 hp (by rw [hlen]; omega) hlv hk, ?_, ?_, hs0, hself 8 (by decide),
    (hM.fr.trans hf).mono fun q h => ?_, hc0, hp⟩
  · rw [hp, bytes_succ, bytes_succ, ← hM.byt]
    congr 1
    · unfold bytesOf
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      rw [hf _ fun h => ?_]
      have e : (ptrAt d (hv m) + BitVec.ofNat 64 j).toNat = (ptrAt d (hv m)).toNat + j :=
        toNat_add_ofNat _ _ (by omega_only [hpN, hj', hr])
      have hin := inRange_add o4 (show j < capAt d (hv m) * 1 by omega_only [hj', hr])
      rcases h with h | h | h
      · obtain ⟨j', hj'', e'⟩ := in_split h
        rw [e', BitVec.add_assoc, ← BitVec.ofNat_add] at hin
        exact hblk (hBm0 _ (by omega_only [hj''])) hin
      · obtain ⟨j', hj'', e'⟩ := in_split (hZ _ h)
        rw [e'] at hin
        exact hblk (hpre.oM j' hj'') hin
      · rw [inRange_iff slN, hs, e] at h
        omega_only [h, hj']
    · rw [show ptrAt d (hv m) + BitVec.ofNat 64 i = sl d m i from rfl, hbyte]
      rfl
  · intro b hb
    rw [bytes_succ, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hM.asc b hb
    · exact hasc
  · rcases h with h | h
    · exact .inl h
    · rcases h with h | h | h
      · exact .inl (.inr (.inr (.inl (B_in hpre (lo := 24) (n := 8) (by decide) h))))
      · exact .inr h
      · refine .inl (.inr (.inr (.inr ?_)))
        cases hq : m.dmem.get? q with
        | none => rfl
        | some x => exact absurd (hslin q h) (hblk (by rw [hq]; rfl))

end

end X86.Pilot.RdStr
