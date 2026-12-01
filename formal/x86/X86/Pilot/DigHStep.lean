module

public import X86.Pilot.DigHStore

/-!
# `hints::digit_hints`: the store's memory

`DigM.store`: the length bumped at the header and the element at the slot give the next group's memory.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] in
theorem pre_succ (m : MachineData) (g : Nat) : pre m (g + 1) = pre m g ++ [el m g] := by
  unfold pre
  rw [List.range_succ, List.map_append]
  rfl

/-- **The store's writes**: the length at the header and the element at the slot. -/
theorem DigM.store {m : MachineData} (hpre : Pre m) {g : Nat} {d d' : DataMem} (h : DigM m g d)
    (hr : g < capAt d (hv m))
    (hf : SameOutside d d' fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m g) 16 q)
    (hk : Kept d d') (hlen : lenAt d' (hv m) = g + 1) (hel : elem d' (ptrAt d (hv m)) 2 g = el m g) :
    DigM m (g + 1) d' := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨slM, slN, sBA, -, hs, hpN⟩ := sl_ok hpre h hr
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, o6⟩ := h.vr.vec.own hc
  have hvn := hv_nat hpre
  have hlen0 := h.len
  unfold Apart at sBA o5 o6
  have wG' := wG hpre
  unfold Apart at wG'
  have hinS : ∀ q, InRange (sl d m g) 16 q → InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q := fun q hq => by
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
      rcases hq with hq | hq
      · have := hinH _ hq; omega
      · rw [inRange_iff (by omega), hs, e] at hq; omega
  have hc0 : word d' (hv m) = word d (hv m) := by
    have := hhw 0 (by decide); rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc0]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq
    · have := hinH _ hq; rw [e] at this; omega
    · have := hinS _ hq; rw [inRange_iff hpN, e] at this; omega
  have hels : elems d (ptrAt d (hv m)) 2 g = pre m g := by have := h.els; rwa [hlen0] at this
  refine ⟨h.vr.keep hc0 hp (by omega) hlv hk, ?_, (h.fr.trans hf).mono fun q hq => ?_⟩
  · rw [hp, hlen, elems_push' hf fun i hi hq => ?_, hels, hel, pre_succ]
    · have e : (ptrAt d (hv m) + BitVec.ofNat 64 i).toNat = (ptrAt d (hv m)).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      rcases hq with hq | hq
      · have := hinH _ hq; rw [e] at this; omega
      · rw [inRange_iff (by omega), hs, e] at hq; omega
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (by rw [hp, hcap]; exact hq))
    · rcases hq with hq | hq
      · have := hinH _ hq
        refine .inr (.inl ?_)
        rw [inRange_iff (by omega_only [w0])]
        omega_only [this, hvn, hW, h0]
      · exact .inr (.inr (by rw [hp, hcap]; exact hinS _ hq))

/-- **The store's writes and `out`'s**: the vector at the header with the element pushed, the frame with `out`. -/
theorem DigM.storeOut {m : MachineData} (hpre : Pre m) {g : Nat} {d d' : DataMem} (h : DigM m g d)
    (hr : g < capAt d (hv m))
    (hf : SameOutside d d' fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m g) 16 q ∨
      InRange (outOf m) 24 q)
    (hk : Kept d d') (hlen : lenAt d' (hv m) = g + 1) (hel : elem d' (ptrAt d (hv m)) 2 g = el m g) :
    VecRel m.dmem d' (hv m) 16 8 0 ∧ elems d' (ptrAt d' (hv m)) 2 (lenAt d' (hv m)) = pre m (g + 1) ∧
      SameOutside m.dmem d' (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt d' (hv m)) (capAt d' (hv m) * 16) q ∨
        InRange base size q ∨ InRange (W m) (stack + 312) q) ∧
      word d' (hv m) = word d (hv m) ∧ ptrAt d' (hv m) = ptrAt d (hv m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨slM, slN, sBA, sOA, hs, hpN⟩ := sl_ok hpre h hr
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, o6⟩ := h.vr.vec.own hc
  have hcO := cur_apart h hc (a := outOf m) (n := 24) (by decide) hpre.oM
  have hvn := hv_nat hpre
  have hlen0 := h.len
  have oW := hpre.oW
  have oG := hpre.oG
  have oN := hpre.oN
  unfold NoWrap at oN
  unfold Apart at sBA o5 o6 hcO oW oG
  have wG' := wG hpre
  unfold Apart at wG'
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hinS : ∀ q, InRange (sl d m g) 16 q → InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q := fun q hq => by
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
      · rw [inRange_iff (by omega), e] at hq; omega
  have hc0 : word d' (hv m) = word d (hv m) := by
    have := hhw 0 (by decide); rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc0]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · have := hinH _ hq; rw [e] at this; omega
    · have := hinS _ hq; rw [inRange_iff hpN, e] at this; omega
    · rw [inRange_iff (by omega), e] at hq; omega
  have hels : elems d (ptrAt d (hv m)) 2 g = pre m g := by have := h.els; rwa [hlen0] at this
  refine ⟨h.vr.keep hc0 hp (by omega) hlv hk, ?_, (h.fr.trans hf).mono fun q hq => ?_, hc0, hp⟩
  · rw [hp, hlen, elems_push' hf fun i hi hq => ?_, hels, hel, pre_succ]
    · have e : (ptrAt d (hv m) + BitVec.ofNat 64 i).toNat = (ptrAt d (hv m)).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      rcases hq with hq | hq | hq
      · have := hinH _ hq; rw [e] at this; omega
      · rw [inRange_iff (by omega), hs, e] at hq; omega
      · rw [inRange_iff (by omega), e] at hq; omega
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inl (by rw [hp, hcap]; exact hq))
    · rcases hq with hq | hq | hq
      · have := hinH _ hq
        refine .inr (.inr (.inr ?_))
        rw [inRange_iff (by omega_only [w0])]
        omega_only [this, hvn, hW, h0]
      · exact .inr (.inl (by rw [hp, hcap]; exact hinS _ hq))
      · exact .inl hq

end

end X86.Pilot.DigH
