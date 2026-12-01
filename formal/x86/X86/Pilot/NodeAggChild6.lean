module

public import X86.Pilot.NodeAggChild5

/-!
# `Node::__aggregate_with`: the children's loop, `clone` of child `i`'s point (574)

`clonePre`: `VecClone.Pre` at the call (RDI the frame's 928, RSI:RDX the point).
`clone_post`: back from it, the copy at 928 a vector new since the entry holding the point; the change (`CX`) is safe
and inside the window, the copy's block or the registry.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- Child `i`'s point's length word, as the length. -/
theorem len104 {i : Nat} : (word m.dmem (chA m i + 104#64)).toNat = lenAt m.dmem (chA m i + 88#64) := by
  unfold lenAt; rw [add3]

/-- **`clone`'s precondition** at 574's call. -/
theorem clonePre (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) {d : MachineData} (hk0 : Kept m.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) (hdf : d.df = false) {i : Nat} (hi : i < nCh m)
    (hdi : d.regs.get64 .rdi = fa m 928)
    (hsi : d.regs.get64 .rsi = ptrAt m.dmem (chA m i + 88#64))
    (hdx : d.regs.get64 .rdx = word m.dmem (chA m i + 104#64))
    (hsM : Mapped d.dmem (ptrAt m.dmem (chA m i + 88#64)) (16 * lenAt m.dmem (chA m i + 88#64))) :
    VecClone.Pre d := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  obtain ⟨hsp', -⟩ := w_kc (Kc := Kc) hpre hsp
  have hv := (hpre.vecs.2.2 i hi).2.2
  have hle := hv.le
  have hn : VecClone.nOf d = lenAt m.dmem (chA m i + 88#64) := by
    unfold VecClone.nOf; rw [show reg d .rdx = _ from hdx, len104]
  have hl64 : lenAt m.dmem (chA m i + 88#64) < 64 := by
    rw [← len104, show chA m i + 104#64 = chA m i + BitVec.ofNat 64 104 from rfl, pt_len hpre hi, lt64 (by
      have := vars_lt m; omega)]
    exact vars_lt m
  have ho : VecClone.outOf d = fa m 928 := hdi
  have hs0 : VecClone.srcOf d = ptrAt m.dmem (chA m i + 88#64) := hsi
  have hWR : (RustAllocKit.WR 48 d).toNat = (G m).toNat - 8 - (stack + 80) := by
    unfold RustAllocKit.WR; rw [toNat_below (by omega_only [hsp', hg, h1, h2, hkc])]; omega_only [hsp']
  have hZ : (VecClone.Zc d).toNat = (G m).toNat - 96 := by
    unfold VecClone.Zc; rw [toNat_below (by omega_only [hsp', hg, h1, h2, hkc])]; omega_only [hsp']
  have h928 := fa_nat hpre (o := 928) (by omega)
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk0 (b := RustAllocKit.WR 48 d) (n := stack + 40 + 48)
    (by omega_only [hWR, hw, hg, h1, h2, hkc]) (by omega_only [hWR, hg, h1, h2, hkc])
  obtain ⟨zM, zN, zG⟩ := win_kept hpre hk0 (b := VecClone.Zc d) (n := 48) (by omega_only [hZ, hw, hg, h1, h2, hkc])
    (by omega_only [hZ, hg, h1, h2])
  obtain ⟨oM, oN, oG⟩ := win_kept hpre hk0 (b := fa m 928) (n := 24) (by omega_only [h928, hw, hg, h1, h2])
    (by omega_only [h928, hg, h1, h2])
  -- The source's facts, for a nonempty point (its capacity then nonzero).
  have key : lenAt m.dmem (chA m i + 88#64) ≠ 0 →
      (ptrAt m.dmem (chA m i + 88#64)).toNat + capAt m.dmem (chA m i + 88#64) * 16 ≤ 2 ^ 64 ∧
      Apart (ptrAt m.dmem (chA m i + 88#64)) (capAt m.dmem (chA m i + 88#64) * 16) base size ∧
      Apart (ptrAt m.dmem (chA m i + 88#64)) (capAt m.dmem (chA m i + 88#64) * 16) (W K m) (stack + K + 8) :=
    fun hn0 => by
      have hc0 : capAt m.dmem (chA m i + 88#64) ≠ 0 := by omega
      obtain ⟨-, -, -, pN, pG, -⟩ := hv.own hc0
      have pW := (ro_ap hpre (ptB_mem hi) (by simp only [blkR, blkAt, ite_eq_right hc0]; omega)).2.1
      simp only [blkR, blkAt, ite_eq_right hc0] at pW
      exact ⟨pN, pG, pW⟩
  refine ⟨⟨by omega_only [hsp', hg, h1, h2, hkc], wM, wN, wG, hdf⟩, by omega_only [hsp', hg, hal, h1, h2],
    by omega_only [hsp', hg, h1, h2, hkc], zM, zN, zG, by rw [hn]; omega_only [hl64], by rw [ho]; exact oM,
    by rw [ho]; exact oN, by rw [ho]; unfold Apart; omega_only [h928, hWR, hg, h1, h2, hkc],
    by rw [ho]; unfold Apart; omega_only [h928, hZ, hg, h1, h2], by rw [ho]; exact oG, by rw [hs0, hn]; exact hsM,
    ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hs0, hn]; unfold NoWrap
    by_cases h0 : lenAt m.dmem (chA m i + 88#64) = 0
    · have := (ptrAt m.dmem (chA m i + 88#64)).isLt; rw [h0]; omega
    · obtain ⟨pN, -, -⟩ := key h0; omega_only [pN, hle]
  all_goals rw [hn] at h
  · obtain ⟨-, -, pW⟩ := key h; unfold Apart at pW
    rw [hs0, hn]; unfold Apart; omega_only [pW, hWR, hw, hg, hle, h1, h2, hkc]
  · obtain ⟨-, -, pW⟩ := key h; unfold Apart at pW
    rw [hs0, hn]; unfold Apart; omega_only [pW, hZ, hw, hg, hle, h1, h2, hkc]
  · obtain ⟨-, pG, -⟩ := key h; unfold Apart at pG
    rw [hs0, hn]; unfold Apart; omega_only [pG, hle]
  · obtain ⟨-, -, pW⟩ := key h; unfold Apart at pW
    rw [ho, hs0, hn]; unfold Apart; omega_only [pW, h928, hw, hg, hle, h1, h2, h3]

/-- What `clone` may change: the copy's header (928) and block, the registry, its stack and red zone. -/
def CX (m : MachineData) (d1 d2 : MachineData) (q : BitVec 64) : Prop :=
  InRange (fa m 928) 24 q ∨ InRange (VecClone.blk d1 d2) (16 * VecClone.nOf d1) q ∨ InRange base size q ∨
    InRange (RustAllocKit.WR 48 d1) (stack + 80) q ∨ InRange (VecClone.Zc d1) 40 q

/-- **Back from `clone`**: its change safe and inside the window, the copy's block (new) or the registry; the copy at
928 a vector new since the entry holding the source's elements. -/
theorem clone_post (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) {d1 d2 : MachineData} (hk0 : Kept m.dmem d1.dmem)
    (hsp : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hdi : d1.regs.get64 .rdi = fa m 928) (hn64 : VecClone.nOf d1 < 64)
    (hsM : Mapped d1.dmem (VecClone.srcOf d1) (16 * VecClone.nOf d1)) (hq : VecClone.Post d1 d2) :
    SafeG (Slot 928 24) m d1.dmem (CX m d1 d2) ∧ SameOutside d1.dmem d2.dmem (CX m d1 d2) ∧
      (∀ q, CX m d1 d2 q → ((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨
        m.dmem.get? q = none) ∧ Kept d1.dmem d2.dmem ∧
      (∀ q, (d1.dmem.get? q).isSome → live d2.dmem q = live d1.dmem q) ∧
      (∀ r, calleeSaved r = true → reg d2 r = reg d1 r) ∧ d2.df = d1.df ∧
      VecAt d2.dmem (fa m 928) 16 ∧ NewBlk d1.dmem 0 0 (blkR d2.dmem (fa m 928) 16) ∧
      vecV d2.dmem (fa m 928) = elV d1.dmem (VecClone.srcOf d1) (VecClone.nOf d1) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hsp', -⟩ := w_kc (Kc := Kc) hpre hsp
  have ho : VecClone.outOf d1 = fa m 928 := hdi
  have hWR : (RustAllocKit.WR 48 d1).toNat = (G m).toNat - 8 - (stack + 80) := by
    unfold RustAllocKit.WR; rw [toNat_below (by omega_only [hsp', hg, h1, h2, hkc])]; omega_only [hsp']
  have hZ : (VecClone.Zc d1).toNat = (G m).toNat - 96 := by
    unfold VecClone.Zc; rw [toNat_below (by omega_only [hsp', hg, h1, h2, hkc])]; omega_only [hsp']
  have h928 := fa_nat hpre (o := 928) (by omega)
  obtain ⟨hcw, hlw, hz, hnz, hfr, hsv⟩ := hq
  rw [ho] at hcw hlw hfr
  have hb : VecClone.blk d1 d2 = ptrAt d2.dmem (fa m 928) := by unfold VecClone.blk PushKit.ptrAt; rw [ho]
  have hcap : capAt d2.dmem (fa m 928) = VecClone.nOf d1 := by unfold capAt VecClone.nOf; rw [hcw]
  have hlen : lenAt d2.dmem (fa m 928) = VecClone.nOf d1 := by unfold lenAt VecClone.nOf; rw [hlw]
  -- The copy's block, new in `d1` (empty when nothing is copied).
  have hfb : ∀ j < 16 * VecClone.nOf d1, d1.dmem.get? (VecClone.blk d1 d2 + BitVec.ofNat 64 j) = none := fun j hj =>
    (hnz (by omega)).2.2.1.2.1 j hj
  have hX : ∀ q, CX m d1 d2 q → (((m.dmem.get? q).isSome ∧ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)) ∨
      ((m.dmem.get? q).isSome ∧ (G m).toNat ≤ q.toNat ∧ Slot 928 24 (q.toNat - (G m).toNat))) ∨
      InRange base size q ∨ d1.dmem.get? q = none := by
    intro q h
    rcases h with h | h | h | h | h
    · rw [inRange_iff (by omega_only [h928, hg, h3]), h928] at h
      exact .inl (.inr ⟨win_some hpre (by omega) (by omega), by omega, by unfold Slot; omega⟩)
    · exact .inr (.inr (in_blk (P := fun q => d1.dmem.get? q = none) hfb h))
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega_only [hWR, hg, h3, h1, h2, hkc]), hWR] at h
      exact .inl (.inl ⟨win_some hpre (by omega) (by omega), by omega, by omega⟩)
    · rw [inRange_iff (by omega_only [hZ, hg, h3, h1, h2, hkc]), hZ] at h
      exact .inl (.inl ⟨win_some hpre (by omega) (by omega), by omega, by omega⟩)
  have hlv : ∀ q, (d1.dmem.get? q).isSome → live d2.dmem q = live d1.dmem q := fun q hq => by
    by_cases h0 : VecClone.nOf d1 = 0
    · exact (hz h0).2 q
    · obtain ⟨-, -, -, -, hA⟩ := hnz h0
      refine hA.keep q fun e => ?_
      have := hfb 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq
      exact absurd hq (by decide)
  refine ⟨fun q h => ?_, hfr, fun q h => ?_, hsv.2.1, hlv, hsv.1, hsv.2.2, ?_, ?_, ?_⟩
  · rcases hX q h with (h | h) | h | h
    · exact .inl ⟨h.1, .inl h.2.2⟩
    · exact .inl ⟨h.1, .inr h.2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases hX q h with (h | h) | h | h
    · exact .inl ⟨h.2.1, by omega⟩
    · exact .inl ⟨by omega, by unfold Slot at h; omega⟩
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      cases e : m.dmem.get? q with
      | none => rfl
      | some _ => have := hk0 q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)
  · by_cases h0 : VecClone.nOf d1 = 0
    · have hc0 : capAt d2.dmem (fa m 928) = 0 := by rw [hcap, h0]
      exact ⟨by omega, by rw [hc0]; decide, fun h => absurd hc0 h⟩
    · obtain ⟨hp0, -, hF, -, hA⟩ := hnz h0
      rw [hb] at hp0 hF hA
      obtain ⟨oM, -⟩ := win_kept hpre hk0 (b := fa m 928) (n := 24) (by omega) (by omega)
      refine ⟨by omega, by rw [hcap]; omega, fun _ => ?_⟩
      rw [hcap, Nat.mul_comm]
      exact ⟨hp0, hA.new, hF.2.2.1, hF.1, hF.2.2.2, apart_fresh hF.2.1 oM hF.1 (by omega) (by decide)⟩
  · intro j hj _
    have hj' : j < 16 * VecClone.nOf d1 := by
      simp only [blkR, blkAt] at hj
      split at hj
      · omega
      · rw [hcap] at hj; omega
    rw [show (blkR d2.dmem (fa m 928) 16).1 = VecClone.blk d1 d2 from hb.symm]
    exact hfb j hj'
  · by_cases h0 : VecClone.nOf d1 = 0
    · unfold vecV elV; rw [hlen, h0, List.range_zero, List.map_nil, List.map_nil]
    · obtain ⟨-, -, hF, hby, -⟩ := hnz h0
      unfold vecV elV
      rw [hlen, ← hb]
      refine List.map_congr_left fun t ht => ?_
      rw [List.mem_range] at ht
      unfold word128
      rw [add3, add3, word_of_bytesOf hby hsM hF.2.2.1 (o := 16 * t + 8) (by omega),
        word_of_bytesOf hby hsM hF.2.2.1 (o := 16 * t) (by omega)]

end

end X86.Pilot.NodeAggChild
