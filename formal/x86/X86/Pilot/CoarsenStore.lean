module

public import X86.Pilot.CoarsenHead
public import X86.Pilot.DigHStore

/-!
# `gkr::coarsen`: the push's and the return's memory

`CM.store`: the length bumped at the header and the coarse range at the slot, with writes to `out` (`Z`) or none.
`CM.outW`: writes to `out` alone. `finish`: the header copied to `out` gives the postcondition's vector.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

variable [AllocModel]

theorem hv_nat {m : MachineData} (hpre : Pre m) : (hv m).toNat = (rspOf m).toNat - 80 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold hv
  rw [toNat_add_ofNat _ _ (by omega), hB]
  omega

/-- **The push's writes**: the length at the header and the coarse range at the slot, `Z` within `out`. -/
theorem CM.store {m : MachineData} (hpre : Pre m) {j : Nat} {d d' : DataMem} (h : CM m j d) (hj : j < nOf m)
    {Z : BitVec 64 → Prop} (hZ : ∀ q, Z q → InRange (outOf m) 24 q)
    (hf : SameOutside d d' fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m) 16 q ∨ Z q)
    (hk : Kept d d') (hlen : lenAt d' (hv m) = lenAt d (hv m) + 1) {x : List (BitVec 64)}
    (hel : elem d' (ptrAt d (hv m)) 2 (lenAt d (hv m)) = x)
    (hx : crs (byOf m) (elem m.dmem (srcOf m) 2 j) = [x]) :
    VecRel m.dmem d' (hv m) 16 8 0 ∧ capAt d' (hv m) = nOf m ∧
      elems d' (ptrAt d' (hv m)) 2 (lenAt d' (hv m)) = pre m (j + 1) ∧
      SameOutside m.dmem d' (fun q => (InRange base size q ∨ InRange (W m) (stack + 128) q ∨
        InRange (ptrAt d' (hv m)) (capAt d' (hv m) * 16) q) ∨ Z q) ∧
      word d' (hv m) = word d (hv m) ∧ ptrAt d' (hv m) = ptrAt d (hv m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨slM, slN, hs, hpN, hr⟩ := sl_ok h hj
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, o6⟩ := h.vr.vec.own hc
  have hcO := cur_apart h hc (a := outOf m) (n := 24) (by decide) hpre.oM
  have hvn := hv_nat hpre
  have oW := hpre.oW
  have oG := hpre.oG
  have oN := hpre.oN
  unfold NoWrap at oN
  unfold Apart at o5 o6 hcO oW oG
  have wG' := wG hpre
  unfold Apart at wG'
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hinS : ∀ q, InRange (sl d m) 16 q → InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q := fun q hq => by
    rw [inRange_iff (by omega), hs] at hq
    rw [inRange_iff hpN]
    omega
  have hinH : ∀ q, InRange (hv m + BitVec.ofNat 64 16) 8 q → (hv m).toNat + 16 ≤ q.toNat ∧
      q.toNat < (hv m).toNat + 24 := fun q hq => by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  have hhw : ∀ o, o + 8 ≤ 16 → word d' (hv m + BitVec.ofNat 64 o) = word d (hv m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      have e : (hv m + BitVec.ofNat 64 (o + i)).toNat = (hv m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rcases hq with hq | hq | hq
      · have := hinH _ hq; omega
      · rw [inRange_iff (by omega), hs, e] at hq; omega
      · have := hZ _ hq; rw [inRange_iff (by omega), e] at this; omega
  have hc0 : word d' (hv m) = word d (hv m) := by
    have := hhw 0 (by decide); rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc0]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · have := hinH _ hq; rw [e] at this; omega
    · have := hinS _ hq; rw [inRange_iff hpN, e] at this; omega
    · have := hZ _ hq; rw [inRange_iff (by omega), e] at this; omega
  have hle := h.vr.vec.le
  refine ⟨h.vr.keep hc0 hp (by omega) hlv hk, by rw [hcap]; exact h.cap, ?_, (h.fr.trans hf).mono fun q hq => ?_,
    hc0, hp⟩
  · rw [hp, hlen, elems_push' hf fun i hi hq => ?_, h.els, hel, pre_succ, hx]
    have e : (ptrAt d (hv m) + BitVec.ofNat 64 i).toNat = (ptrAt d (hv m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · have := hinH _ hq; rw [e] at this; omega
    · rw [inRange_iff (by omega), hs, e] at hq; omega
    · have := hZ _ hq; rw [inRange_iff (by omega), e] at this; omega
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (by rw [hp, hcap]; exact hq)))
    · rcases hq with hq | hq | hq
      · have := hinH _ hq
        refine .inl (.inr (.inl ?_))
        rw [inRange_iff (by omega_only [w0])]
        omega_only [this, hvn, hW, h0]
      · exact .inl (.inr (.inr (by rw [hp, hcap]; exact hinS _ hq)))
      · exact .inr hq

/-- **Writes to `out` alone**. -/
theorem CM.outW {m : MachineData} (hpre : Pre m) {j : Nat} {d d' : DataMem} (h : CM m j d)
    (hf : SameOutside d d' (InRange (outOf m) 24)) (hk : Kept d d') :
    VecRel m.dmem d' (hv m) 16 8 0 ∧ capAt d' (hv m) = nOf m ∧
      elems d' (ptrAt d' (hv m)) 2 (lenAt d' (hv m)) = pre m j ∧
      SameOutside m.dmem d' (fun q => (InRange base size q ∨ InRange (W m) (stack + 128) q ∨
        InRange (ptrAt d' (hv m)) (capAt d' (hv m) * 16) q) ∨ InRange (outOf m) 24 q) ∧
      word d' (hv m) = word d (hv m) ∧ ptrAt d' (hv m) = ptrAt d (hv m) ∧ lenAt d' (hv m) = lenAt d (hv m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hvn := hv_nat hpre
  have oW := hpre.oW
  have oG := hpre.oG
  have oN := hpre.oN
  unfold NoWrap at oN
  unfold Apart at oW oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hhw : ∀ o, o + 8 ≤ 24 → word d' (hv m + BitVec.ofNat 64 o) = word d (hv m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
      omega
  have hc0 : word d' (hv m) = word d (hv m) := by
    have := hhw 0 (by decide); rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hl : lenAt d' (hv m) = lenAt d (hv m) := by unfold lenAt; rw [hhw 16 (by decide)]
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc0]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  have hle := h.vr.vec.le
  refine ⟨h.vr.keep hc0 hp (by omega) hlv hk, by rw [hcap]; exact h.cap, ?_, (h.fr.trans hf).mono fun q hq => ?_,
    hc0, hp, hl⟩
  · rw [hp, hl, elems_keep hf fun i hi hq => ?_]
    · exact h.els
    have hc : capAt d (hv m) ≠ 0 := by
      have := h.len_le
      intro h0'
      rw [h0'] at hle
      have : lenAt d (hv m) = 0 := by omega
      rw [this] at hi
      omega
    obtain ⟨-, -, -, o4, -, -⟩ := h.vr.vec.own hc
    have hcO := cur_apart h hc (a := outOf m) (n := 24) (by decide) hpre.oM
    unfold Apart at hcO
    unfold NoWrap at o4
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (by rw [hp, hcap]; exact hq)))
    · exact .inr hq

/-- **The header copied to `out`**: the postcondition's vector. -/
theorem finish {m : MachineData} (hpre : Pre m) {d : DataMem} (hvr : VecRel m.dmem d (hv m) 16 8 0)
    (hcap : capAt d (hv m) = nOf m) (hels : elems d (ptrAt d (hv m)) 2 (lenAt d (hv m)) = pre m (nOf m))
    (hfr : SameOutside m.dmem d (fun q => (InRange base size q ∨ InRange (W m) (stack + 128) q ∨
      InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q) ∨ InRange (outOf m) 24 q))
    (hwc : word d (outOf m) = word d (hv m)) (hwp : ptrAt d (outOf m) = ptrAt d (hv m))
    (hwl : lenAt d (outOf m) = lenAt d (hv m)) :
    VecRel m.dmem d (outOf m) 16 8 0 ∧ capAt d (outOf m) = nOf m ∧
      elems d (ptrAt d (outOf m)) 2 (lenAt d (outOf m)) = coarsenM (byOf m) (ins m) ∧
      SameOutside m.dmem d (fun q => InRange (outOf m) 24 q ∨
        InRange (ptrAt d (outOf m)) (capAt d (outOf m) * 16) q ∨ InRange base size q ∨
        InRange (W m) (stack + 128) q) := by
  have hcap' : capAt d (outOf m) = capAt d (hv m) := by unfold capAt; rw [hwc]
  have hA : capAt d (hv m) ≠ 0 → Apart (ptrAt d (hv m)) (capAt d (hv m) * 16) (outOf m) 24 := fun hc => by
    obtain ⟨-, -, -, o4, -, -⟩ := hvr.vec.own hc
    exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) (by decide) fun i hi hin => by
      obtain ⟨j, hj, hj'⟩ := in_split hin
      have := hpre.oM i hi
      rw [hj', hvr.nb j hj not_in0] at this
      exact absurd this (by decide)
  refine ⟨DigH.VecRel.move hvr hwc hwp hwl hA, by rw [hcap', hcap], by rw [hwp, hwl, hels, pre_eq],
    hfr.mono fun q hq => ?_⟩
  rw [hwp, hcap']
  rcases hq with (hq | hq | hq) | hq
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))
  · exact .inr (.inl hq)
  · exact .inl hq

end

end X86.Pilot.Coarsen
