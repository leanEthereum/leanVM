module

public import X86.Pilot.RdStrEntry

/-!
# `bytes::Reader::string`: the entry's leaves

`retEmpty` (`n = 0`), `retNone` (the slice shorter than `n`), `toHead` (the loop's head), and `entry`.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel] [XHostV]

/-- The frame of a walk from the entry writing within the frame, `self` and `out`. -/
theorem e0_fr {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData} (hm : Match (E0 m) S d)
    (hwf : (E0 m).WF) {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl : ∀ p ∈ lim, p = (0, 8, 80) ∨ (p.1 = 1 ∧ p.2.2 ≤ 16) ∨ (p.1 = 2 ∧ p.2.2 ≤ 24)) :
    SameOutside m.dmem d.dmem fun q => InRange (outOf m) 24 q ∨ InRange (selfOf m) 16 q ∨
      InRange (W m) (stack + 280) q := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBn' := hBn
  have oN := hpre.oN
  have sN := hpre.sN
  unfold NoWrap at hBn' oN sN
  refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  rcases hl p hp with rfl | ⟨h, hh⟩ | ⟨h, hh⟩
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inr (B_in hpre (lo := 8) (n := 72) (by decide) ?_))
    simp only at h1 h2
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [h] at hb
    simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inl ?_)
    rw [inRange_iff sN]
    omega
  · rw [h] at hb
    simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff oN]
    omega

omit [XHostV] in
/-- The registry through a change within `out`, `self` and the stack. -/
theorem live_osw {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d fun q => InRange (outOf m) 24 q ∨ InRange (selfOf m) 16 q ∨
      InRange (W m) (stack + 280) q) : ∀ q, live d q = live m.dmem q :=
  MallocKit.live_eq hf fun i hi hq => by
    have b0 := base_nw (self := ‹AllocModel›)
    rcases hq with hq | hq | hq
    · exact not_inRange_of_apart hpre.oG.symm b0 hpre.oN hi hq
    · exact not_inRange_of_apart hpre.sG.symm b0 hpre.sN hi hq
    · exact not_inRange_of_apart ((wG hpre).symm.mono (Nat.le_refl _) (by omega)) b0 ((wNw hpre).mono (by omega)) hi
        hq

theorem ult_n {m : MachineData} (hpre : Pre m) :
    (SBool.cmp .ult .W64 (.load 1 8 8) nS).eval (E0 m) = decide (lnOf m < nOf m) := by
  obtain ⟨-, l8, hn⟩ := e0_vals hpre
  show CmpOp.apply .ult .W64 ((E0 m).load 1 8 8) (nS.eval (E0 m)) = _
  rw [l8, hn, ultN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nOf_lt m; omega)]
  rfl

omit [AllocModel] in
theorem zero_n {m : MachineData} :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval (E0 m) = decide (nOf m = 0) :=
  zero32 _

end

end X86.Pilot.RdStr
