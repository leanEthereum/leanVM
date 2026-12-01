module

public import X86.Pilot.BSZeroDefs

/-!
# `deferred::bytecode_sums`: the zero point's branch, `malloc`

`z154`: walk `w154` (`table.len() > 1023`, else the slice's panic), `malloc(16384)` by its contract, to `A159`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem ws_av8 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 8, 16)] = true := rfl

/-- A frame word misses a callee's frame: data memory, apart from the registry, above its window at 16. -/
theorem word_miss {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {o j : Nat}
    (ho1 : 16 ≤ o) (h2 : o + j < 240) {lo : BitVec 64} {n : Nat} (hlo : lo.toNat + n ≤ (B m).toNat + 16) :
    ¬(d.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange lo n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have e := fa hpre h2
  rintro (hq | hq | hq)
  · have := (hBm.of_kept hk) (o + j) h2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rw [hq] at this
    exact absurd this (by decide)
  · have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at hBg
    rw [inRange_iff b0, e] at hq
    rw [hB] at hBg
    omega_only [hq, hBg, h2, h0, hk0]
  · rw [hB] at hlo
    rw [inRange_iff (by omega_only [hlo, h0, h1, hk0]), e] at hq
    omega_only [hq, hlo, ho1, h2, h0, hk0]

/-- `malloc`'s window from the frame's base plus 8 lies in the stack. -/
theorem win_ok {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (win d).toNat = (rspOf m).toNat - 224 - stack ∧ Mapped d.dmem (win d) (stack + 8) ∧ NoWrap (win d) (stack + 8) ∧
      Apart (win d) (stack + 8) base size := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hs : (rspOf d).toNat = (rspOf m).toNat - 224 := by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hwn : (win d).toNat = (rspOf m).toNat - 224 - stack := by
    unfold win; rw [toNat_below (by omega_only [hs, h0, hk0]), hs]
  obtain ⟨hm, hn⟩ := part_ok hpre.wMap hpre.wNw hk (b := win d) (n := stack + 8) (by omega_only [hwn, hW, h0, hk0])
    (by omega_only [hwn, hW, h0, hk0])
  refine ⟨hwn, hm, hn, ?_⟩
  have g := hpre.wG
  unfold Apart at g ⊢
  omega_only [g, hwn, hW, h0, hk0]

end

end X86.Pilot.BS
