module

public import X86.Pilot.PBEntry

/-!
# `coverage::Region::plan`: the entry step

`entry`: walk `w0` (the pushes, the spills), then `sorted_firsts(raw)` by its contract, to `A19`.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.PBWalks X86.Code.F.Plan_44ada0a6
open X86.Pilot.ReplaySc (nin0)

@[expose] public section

variable [AllocModel]

/-- A frame address as a number. -/
theorem fa {m : MachineData} (hpre : Pre m) {o j : Nat} (h : o + j < 320) :
    (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 312 + o + j := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h]), hB, Nat.add_assoc]

theorem fa0 {m : MachineData} (hpre : Pre m) {o : Nat} (h : o < 320) :
    (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 312 + o := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h]), hB]

/-- A byte of the frame above its first 16 bytes and outside `out`'s 24 bytes at `o` misses a callee's frame (`out`,
the registry, the window up to the frame's base plus 16, what was not data memory). -/
theorem frame_miss {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) {o j : Nat} (ho : o + 24 ≤ j ∨ j < o)
    (h16 : 16 ≤ j) (hj2 : j < 320) (ho2 : o + 24 ≤ 320) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (B m + BitVec.ofNat 64 o) 24 q ∨ InRange base size q ∨ InRange (W m) (stack + 296) q ∨
      d.dmem.get? q = none) : ¬X (B m + BitVec.ofNat 64 j) := fun hq => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have e := fa0 hpre (o := j) (by omega_only [hj2])
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  rcases hX _ hq with h | h | h | h
  · rw [inRange_iff (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [ho2, h0, h1]),
      fa0 hpre (by omega_only [ho2]), e] at h
    omega_only [h, ho, h0, h1]
  · rw [inRange_iff (by have := base_nw (self := ‹AllocModel›); unfold NoWrap at this; exact this), e] at h
    unfold Apart at hBg
    rw [hB] at hBg
    omega_only [h, hBg, hj2, h0, h1]
  · unfold W at h
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), e, hW'] at h
    omega_only [h, h16, h0, h1]
  · have := (hBm.of_kept hk) j hj2
    rw [h] at this
    exact absurd this (by decide)

/-- `frame_miss` for `sorted_firsts`' frame, from a call at the frame's base with `out` at `o`. -/
theorem sf_miss {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {o j : Nat} (hdi : reg d .rdi = B m + BitVec.ofNat 64 o) (ho : o + 24 ≤ j ∨ j < o) (h16 : 16 ≤ j) (hj2 : j < 320)
    (ho2 : o + 24 ≤ 320) :
    ¬(InRange (Sf.outOf d) 24 (B m + BitVec.ofNat 64 j) ∨ InRange base size (B m + BitVec.ofNat 64 j) ∨
      InRange (winBase d 176 120) (stack + 296) (B m + BitVec.ofNat 64 j) ∨
      d.dmem.get? (B m + BitVec.ofNat 64 j) = none) :=
  frame_miss hpre hk ho h16 hj2 ho2 (X := fun q => InRange (Sf.outOf d) 24 q ∨ InRange base size q ∨
    InRange (winBase d 176 120) (stack + 296) q ∨ d.dmem.get? q = none) fun q hq => by
    unfold Sf.outOf at hq
    rw [hdi, winB hpre hsp] at hq
    exact hq

/-- Through `sorted_firsts`' frame from a call at the frame's base: the memory every point keeps. -/
theorem Mem.sf {m d d' : MachineData} (hpre : Pre m) (h : Mem m d) (hk : Kept m.dmem d.dmem) {o : Nat}
    (ho1 : 16 ≤ o) (ho2 : o + 24 ≤ 312)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange (B m + BitVec.ofNat 64 o) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q ∨ d.dmem.get? q = none)) (hkp : Keep d d') : Mem m d' := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  refine ⟨(h.fr.trans hf).mono fun q hq => ?_, fun q hq => (hkp q (hk q hq)).trans (h.keep q hq)⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact hq
  · refine .inr (.inl (frame_in hpre ?_))
    rw [inRange_iff (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [ho2, h0, h1]),
      fa0 hpre (by omega_only [ho2])] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1]), hB]
    omega_only [hq, ho1, ho2, h0, h1]
  · exact .inl hq
  · refine .inr (.inl ?_)
    unfold W at hq ⊢
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), hW'] at hq
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), hW']
    omega_only [hq]
  · refine .inr (.inr ?_)
    cases hm : m.dmem.get? q with
    | none => rfl
    | some x =>
      have := hk q (by rw [hm]; rfl)
      rw [hq] at this
      exact absurd this (by decide)

omit [AllocModel] in
/-- A block not data memory at `d` is not at the entry either. -/
theorem born_of {m d : MachineData} (hk : Kept m.dmem d.dmem) {q : BitVec 64} (h : d.dmem.get? q = none) :
    m.dmem.get? q = none := by
  cases hm : m.dmem.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hm]; rfl)
    rw [h] at this
    exact absurd this (by decide)

variable [XHostV]

end

end X86.Pilot.PB
