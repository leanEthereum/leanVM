module

public import X86.Pilot.CoordAlloc

/-!
# `tables::C::coord`, the recursive call's precondition

The callee at element `j` of `S(cs)`: its output this frame's 32 bytes at 32, its `C` the element, the caller's
`base`; its stack the caller's below this frame, its depth smaller (`recPre`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

/-- Part of a mapped range is mapped. -/
theorem mapped_sub {d : DataMem} {a b : BitVec 64} {n n' : Nat} (h : Mapped d a n) (hnw : NoWrap a n)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : Mapped d b n' := by
  unfold NoWrap at hnw
  have e : b = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [e]
  exact h.shift (by omega)

variable [XHostV] [AllocModel]

/-- **The recursive call's precondition**, at element `j`. -/
theorem recPre {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List C} (hs : SOk m q cs) {j : Nat}
    (hj : j < cs.length) {d : MachineData} (hdi : outOf d = B m + BitVec.ofNat 64 32)
    (hsi : pOf d = q + BitVec.ofNat 64 (24 * j)) (hsp : rspOf d = B m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Wl m)) (hdf : d.df = false) :
    cOf d = cs[j] ∧ dOf d < dOf m ∧ Pre d := by
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hnFd : nF d = 112 * dOf d + stack + 144 := rfl
  have hqw := hs.nw
  unfold NoWrap at hqw
  have hlt := hs.lt
  have gk := hpre.kG
  have jk := hpre.jk
  have jG := hpre.jG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at gk jk jG
  have hZW : ∀ a, Zm m a → (m.dmem.get? a).isSome → ¬Wl m a := fun a ha hs h => by
    rcases h with h | h | h
    · exact ha.1 (h.mono (by omega))
    · exact ha.2.1 h
    · rw [h] at hs; exact absurd hs (by decide)
  have hch : CAt d.dmem (Zm m) (pOf d) cs[j] := by rw [hsi]; exact (hs.ch j hj).keep hf hZW
  have hc : cOf d = cs[j] := cOf_eq hch
  have hdd : dOf d < dOf m := by unfold dOf; rw [hc, hs.c]; exact C.depth_lt cs j hj
  have hFd : (F d).toNat = (B m).toNat - nF d := by
    rw [show F d = rspOf d - BitVec.ofNat 64 (nF d) from rfl, hsp, toNat_below (by omega)]
  have hB32 : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hYY : ∀ a, Zm m a → Zm d a := fun a ha => ⟨fun h => ha.1 (by
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega), ha.2.1, fun h => ha.1 (by
    rw [hdi, inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega), ha.2.2.2⟩
  have hpj : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  refine ⟨hc, hdd, by rw [hc]; exact hch.mono hYY, by rw [hsi]; unfold NoWrap; omega,
    by rw [hdi]; exact (kmap hpre hk).shift (by omega), by rw [hdi]; unfold NoWrap; omega,
    by rw [hdi]; unfold Apart; omega, by rw [hdi]; unfold Apart; omega, by rw [hdi]; unfold Apart; omega,
    by rw [hsp]; omega, ?_, by unfold NoWrap; omega, by unfold Apart; omega, hdf, hpre.jMap.of_kept hk, hpre.jNw,
    fun t ht => ?_, by unfold Apart; omega, hpre.jG⟩
  · exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  · rw [← hpre.jt t ht]
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add] at h
    have hji : (jtT + BitVec.ofNat 64 (8 * t + i)).toNat = jtT.toNat + (8 * t + i) := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h
    · rw [inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · have := hpre.jMap (8 * t + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)

end

end X86.Pilot.Coord
