module

public import X86.Pilot.FmAddMid

/-!
# `leaf::Formula::add`: `Mid` through a store, a merge and `grow_one`

`mid_push`: the next term and the length written into a vector with room. `mid_merge`: the last term's weight gains
a value. `mid_grow`: `grow_one`'s result read back (`PushKit.growPost`), the vector with room after.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **A store**: term `e` at the vector's next slot and the length plus one, the vector with room. -/
theorem mid_push {m : MachineData} (hpre : Pre m) {d d' : DataMem} {ts : List (Tm × V)} {kv : V} {e : Tm × V}
    (hM : Mid m d 1 ts kv) (hr : lenAt d (vOf m) < capAt d (vOf m))
    (hf : SameOutside d d' fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨
      InRange (eA (ptrAt d (vOf m)) (lenAt d (vOf m))) 40 q)
    (hk : Kept d d') (hl : lenAt d' (vOf m) = lenAt d (vOf m) + 1)
    (he : entAt d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m))) = e)
    (hkd : (word d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m)))).toNat < 3) :
    Mid m d' 0 (ts ++ [e]) kv := by
  have hc : capAt d (vOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hc
  have hN := o4
  have hO := o6
  have hvN := hpre.vN
  unfold NoWrap at hN hvN
  unfold Apart at hO
  have hslot : ∀ q, InRange (eA (ptrAt d (vOf m)) (lenAt d (vOf m))) 40 q →
      InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 40) q := fun q h => by
    unfold eA at h
    rw [inRange_add_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  have hh := hdr_keep hpre hM hc hf hslot
  have hcp : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [hh.c]
  have hold : ∀ t < lenAt d (vOf m), ∀ o, o + 8 ≤ 40 → word d' (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) =
      word d (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    refine hf.word fun i hi h => ?_
    rw [eA_add, ← add_ofNat_add] at h
    rcases h with h | h
    · rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · unfold eA at h; rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  have hblk : blkAt d' (vOf m) 40 = blkAt d (vOf m) 40 := by unfold blkAt; rw [hcp]
  have hb : blkAt d (vOf m) 40 = capAt d (vOf m) * 40 := by unfold blkAt; simp only [hc, ↓reduceIte]
  refine ⟨⟨by rw [hl, hcp]; omega, by rw [hcp]; exact hM.vec.capOk, fun _ => ?_⟩, ?_, ?_, by rw [hh.k]; exact hM.k,
    by rw [hh.p, hblk]; exact hM.grown.keep hh.live, (hM.fr.trans hf).mono fun q h => ?_, KeptOut.trans hM.ko hk,
    by rw [hcp, hh.p]; exact hM.bW, by rw [hcp, hh.p]; exact hM.bk, by rw [hl]; have := hM.fit; omega,
    by rw [hcp]; exact hM.cap0⟩
  · rw [hcp, hh.p]
    exact ⟨o1, by rw [hh.live]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hh.p, hl]
    intro t ht
    by_cases h : t < lenAt d (vOf m)
    · have := hold t h 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact hM.kinds t h
    · rw [show t = lenAt d (vOf m) by omega]; exact hkd
  · rw [hh.p, hl, ents_succ, ents_congr2 hold, he, hM.ents]
  · rcases h with h | h | h
    · exact h
    · left; left
      rw [inRange_add_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · exact wr_of_grown hM.grown (by rw [hb]; exact hslot q h)

/-- **A merge**: the last term's weight gains `u`, nothing else written. -/
theorem mid_merge {m : MachineData} (hpre : Pre m) {d d' : DataMem} {ts : List (Tm × V)} {kv : V} {u : V}
    (hM : Mid m d 1 ts kv) (hn : lenAt d (vOf m) ≠ 0)
    (hf : SameOutside d d' (InRange (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 24) 16))
    (hk : Kept d d')
    (h24 : word d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 24) =
      word d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 24) ^^^ FieldPowers.lo u)
    (h32 : word d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 32) =
      word d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 32) ^^^ FieldPowers.hi u) :
    Mid m d' 0 (ents d (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) ++
      [((entAt d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1))).1,
        (entAt d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1))).2 ^^^ u)]) kv := by
  have hle := hM.vec.le
  have hc : capAt d (vOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hc
  have hN := o4
  have hO := o6
  have hvN := hpre.vN
  unfold NoWrap at hN hvN
  unfold Apart at hO
  have hslot : ∀ q, InRange (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 24) 16 q →
      InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 40) q := fun q h => by
    rw [eA_add, inRange_add_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  have hh := hdr_keep hpre hM hc (hf.mono fun q h => .inr h) hslot
  have hcp : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [hh.c]
  have hl : lenAt d' (vOf m) = lenAt d (vOf m) := by
    unfold lenAt
    rw [hf.word fun i hi h => by
      rw [← add_ofNat_add] at h
      have := hslot _ h
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega]
  have hold : ∀ t < lenAt d (vOf m) - 1, ∀ o, o + 8 ≤ 40 → word d' (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) =
      word d (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    refine hf.word fun i hi h => ?_
    rw [eA_add, ← add_ofNat_add, eA_add, inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hl8 : ∀ o, o + 8 ≤ 24 → word d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 o) =
      word d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1) + BitVec.ofNat 64 o) := by
    intro o ho
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add, eA_add, eA_add, inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hblk : blkAt d' (vOf m) 40 = blkAt d (vOf m) 40 := by unfold blkAt; rw [hcp]
  have hb : blkAt d (vOf m) 40 = capAt d (vOf m) * 40 := by unfold blkAt; simp only [hc, ↓reduceIte]
  have hlast : entAt d' (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1)) =
      ((entAt d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1))).1,
        (entAt d (eA (ptrAt d (vOf m)) (lenAt d (vOf m) - 1))).2 ^^^ u) := by
    have w0 := hl8 0 (by decide)
    rw [BitVec.add_zero] at w0
    unfold entAt
    rw [w0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      hl8 8 (by decide), hl8 16 (by decide), h24, h32, ← pair_xor, FieldPowers.pair_split]
  refine ⟨⟨by rw [hl, hcp]; omega, by rw [hcp]; exact hM.vec.capOk, fun _ => ?_⟩, ?_, ?_, by rw [hh.k]; exact hM.k,
    by rw [hh.p, hblk]; exact hM.grown.keep hh.live, (hM.fr.trans hf).mono fun q h => ?_, KeptOut.trans hM.ko hk,
    by rw [hcp, hh.p]; exact hM.bW, by rw [hcp, hh.p]; exact hM.bk, by rw [hl]; have := hM.fit; omega,
    by rw [hcp]; exact hM.cap0⟩
  · rw [hcp, hh.p]
    exact ⟨o1, by rw [hh.live]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hh.p, hl]
    intro t ht
    by_cases h : t < lenAt d (vOf m) - 1
    · have := hold t h 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact hM.kinds t ht
    · have := hl8 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [show t = lenAt d (vOf m) - 1 by omega, this]
      exact hM.kinds _ (by omega)
  · rw [hh.p, hl, show lenAt d (vOf m) = lenAt d (vOf m) - 1 + 1 by omega, ents_succ, ents_congr2 hold,
      Nat.add_sub_cancel, hlast]
  · rcases h with h | h
    · exact h
    · exact wr_of_grown hM.grown (by rw [hb]; exact hslot q h)

end

end X86.Pilot.FmAdd
