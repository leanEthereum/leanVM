module

public import X86.Pilot.FmAddMid2

/-!
# `leaf::Formula::add`: `Mid` through `grow_one`

`mid_grow`: a full vector after `grow_one` (`PushKit.growPost`'s facts): the terms copied, the constant kept, the block
grown (`Grown.trans`), the vector with room.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.GrowKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem ncap_gt (c : Nat) : c + 1 ≤ ncap 40 c ∧ 2 * c ≤ ncap 40 c ∧ ncap 40 c ≤ max 4 (2 * c + 1) := by
  unfold ncap GrowAmortized.minNZ
  simp only [show ¬((40 : Nat) = 1) by decide, ↓reduceIte, show (40 : Nat) < 1025 by decide]
  omega

/-- **`grow_one` at a full vector**: the vector with room, `Mid` kept. -/
theorem mid_grow {m : MachineData} (hpre : Pre m) {d d1 : DataMem} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d 1 ts kv) (hfull : lenAt d (vOf m) = capAt d (vOf m)) (hV : VecAt d1 (vOf m) 40)
    (hc1 : capAt d1 (vOf m) = ncap 40 (capAt d (vOf m))) (hl1 : lenAt d1 (vOf m) = lenAt d (vOf m))
    (hmv : Moved d d1 (ptrAt d (vOf m)) (blkAt d (vOf m) 40) (ptrAt d1 (vOf m)) (ncap 40 (capAt d (vOf m)) * 40) 8)
    {Wg : BitVec 64 → Prop}
    (hF : SameOutside d d1 fun q => InRange (vOf m) 16 q ∨ InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 40) q ∨
      InRange (ptrAt d1 (vOf m)) (ncap 40 (capAt d (vOf m)) * 40) q ∨ InRange base size q ∨ Wg q)
    (hWg : ∀ q, Wg q → InRange (W (nK m) m) (stack + nK m) q)
    (hko : ∀ q, ¬InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 40) q → (d.get? q).isSome → (d1.get? q).isSome) :
    Mid m d1 1 ts kv ∧ lenAt d1 (vOf m) < capAt d1 (vOf m) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨n1, n2, n3⟩ := ncap_gt (capAt d (vOf m))
  have hN0 : ncap 40 (capAt d (vOf m)) * 40 ≠ 0 := by omega
  have hb1 : blkAt d1 (vOf m) 40 = ncap 40 (capAt d (vOf m)) * 40 := by
    unfold blkAt; rw [hc1]; simp only [show ncap 40 (capAt d (vOf m)) ≠ 0 by omega, ↓reduceIte]
  have hgs : Grown d d1 (ptrAt d (vOf m)) (blkAt d (vOf m) 40) (ptrAt d1 (vOf m)) (ncap 40 (capAt d (vOf m)) * 40) :=
    Grown.of_realloc (Realloc.of_moved hmv) hN0
  have hg : Grown m.dmem d1 (ptrM m) (blkM m) (ptrAt d1 (vOf m)) (blkAt d1 (vOf m) 40) := by
    rw [hb1]
    refine Grown.trans hM.grown hgs hM.ko (fun h0 h1 => ?_) (fun _ => hN0)
    have hc := hM.cap0
    unfold blkM blkAt at h0
    unfold blkAt at h1
    unfold capM at hc
    split at h0
    · exact h0 rfl
    · next h => split at h1
                · next h' => exact hc h h'
                · exact absurd h1 (Nat.mul_ne_zero (by assumption) (by decide))
  have hcopy : ∀ i < 40 * lenAt d (vOf m),
      d1.get? (ptrAt d1 (vOf m) + BitVec.ofNat 64 i) = d.get? (ptrAt d (vOf m) + BitVec.ofNat 64 i) := by
    intro i hi
    refine hmv.2.2.2.2.2.1 i ?_
    have hb : blkAt d (vOf m) 40 = capAt d (vOf m) * 40 := by
      unfold blkAt; simp only [show capAt d (vOf m) ≠ 0 by omega, ↓reduceIte]
    rw [hb]
    omega
  have hw := ents_words_of_copy hcopy
  have hkN := hpre.kN
  have hvN := hpre.vN
  have hkW := hpre.kW
  have hkG := hpre.kG
  have hvk := hpre.vk
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hkN hvN hbN
  unfold Apart at hkW hkG hvk
  have hkm : Mapped d (kP m) 16 := mapped_mid hpre hM.ko hpre.kM hpre.kN hpre.bk
  have hkout : ∀ i < 16, ¬InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 40) (kP m + BitVec.ofNat 64 i) := by
    intro i hi h
    unfold blkAt at h
    split at h
    · simp only [InRange, Nat.not_lt_zero] at h
    · next hc =>
      have := hM.bk hc
      have o4 := (hM.vec.own hc).2.2.2.1
      unfold Apart at this
      unfold NoWrap at o4
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hk8 : ∀ o, o + 8 ≤ 16 → word d1 (kP m + BitVec.ofNat 64 o) = word d (kP m + BitVec.ofNat 64 o) := by
    intro o ho
    refine hF.word fun i hi h => ?_
    rw [← add_ofNat_add] at h
    rcases h with h | h | h | h | h
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · exact hkout _ (by omega) h
    · exact hmv.not_new (hkm _ (by omega)) (hkout _ (by omega)) h
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · have := hWg _ h
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this; omega
  have hk : kAt d1 (kP m) = kAt d (kP m) := by
    have h0 := hk8 0 (by decide)
    rw [add_ofNat_zero] at h0
    unfold kAt
    rw [h0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hk8 8 (by decide)]
  have hpos : 0 < blkAt d1 (vOf m) 40 := by rw [hb1]; omega
  have hpn : NoWrap (ptrAt d1 (vOf m)) (blkAt d1 (vOf m) 40) := by rw [hb1]; exact hmv.2.1
  have hblk1 : capAt d1 (vOf m) * 40 = blkAt d1 (vOf m) 40 := by rw [hb1, hc1]
  refine ⟨⟨hV, ?_, ?_, by rw [hk]; exact hM.k, hg, (hM.fr.trans hF).mono fun q h => ?_, fun q hq hs => ?_,
    fun _ => ?_, fun _ => ?_, by rw [hl1]; exact hM.fit, fun _ => by rw [hc1]; omega⟩, by rw [hl1, hc1]; omega⟩
  · rw [hl1]; exact kinds_congr2 hM.kinds hw
  · rw [hl1, ents_congr2 hw]; exact hM.ents
  · rcases h with h | h | h | h | h | h
    · exact h
    · left; left
      rw [inRange_iff (by omega)] at h ⊢
      omega
    · exact wr_of_grown hM.grown h
    · by_cases ho : InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 40) q
      · exact wr_of_grown hM.grown ho
      · refine wr_of_none hM.fr ?_
        have := hmv.2.2.2.2.2.2.1 _ h (by rw [self_add_sub]; exact ho)
        rwa [self_add_sub] at this
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (hWg q h)))))
  · have hs' := hM.ko q hq hs
    by_cases hb : InRange (ptrAt d (vOf m)) (blkAt d (vOf m) 40) q
    · have := hM.grown.1 _ hb (by rw [self_add_sub]; exact hq)
      rw [self_add_sub] at this
      rw [this] at hs
      exact absurd hs (by decide)
    · exact hko q hb hs'
  · rw [hblk1]
    exact apart_of_grown hpre hg hpn hpos (by omega) hpre.stk.wMap hpre.stk.wNw hpre.bW
  · rw [hblk1]
    exact apart_of_grown hpre hg hpn hpos (by decide) hpre.kM hpre.kN hpre.bk

end

end X86.Pilot.FmAdd
