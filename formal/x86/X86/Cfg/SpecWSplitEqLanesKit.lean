module

public import X86.Pilot.SplitEqLanes
public import X86.Cfg.SpecWNC18Kit
public import X86.Cfg.SpecWPartial16

/-!
# `SplitEq::lanes`, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the output and the 768 bytes below the return address. The walks write the saves
(`covSA`), the aligned frame (`covG`) or the output (`covOut`); `partial`'s window (its output and red zone below the
frame) by `pWin`, `mul_unreduced`'s (the frame) by `mWin`, `reduce`'s (the output) by `rWin`. Each walk's writes by a
fresh decision.
-/

namespace X86.Pilot.SplitEqLanes

open X86.Sym X86.Code.F.Lanes_1083684c

@[expose] public section

theorem wE_w : allWithin (run code jumps [8] 0 SE) [(0, 0, 32)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [14] 8 SB) [(3, 0, 128)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [26] 14 SC) [(0, 0, 576)] = true := by decide +kernel
theorem wC2_w : allWithin (run code jumps [] 26 SC2) [(0, 0, 576)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [] 51 SD) [(0, 0, 576)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [] 66 SD) [(0, 0, 576)] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps [] 69 SG) [] = true := by decide +kernel

/-- What every step may write: the output, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outOf m) 128 p ∨ InRange (T m) 768 p

variable [XHostV]

/-- The aligned frame. -/
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 576 → Wt m q := by
  have hg := geo hpre.kLo hpre.kNw
  have := hg.g; have := hg.t; have := hg.lo; have := hg.hi
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The saves. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 32 → Wt m q := by
  have hg := geo hpre.kLo hpre.kNw
  have := hg.sa; have := hg.t; have := hg.lo; have := hg.hi
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The output. -/
theorem covOut {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (outOf m).toNat + 0 ≤ q.toNat → q.toNat < (outOf m).toNat + 128 → Wt m q := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  exact fun q h1 h2 => .inl (inRange_of_nat o0 (by omega) h2)

/-- `partial`'s window: its output at frame byte 32, its red zone below the frame. -/
theorem pWin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = G m + BitVec.ofNat 64 32) : ∀ p, Partial16.Wt d p → Wt m p := by
  have hg := geo hpre.kLo hpre.kNw
  have := hg.g; have := hg.t; have := hg.lo; have := hg.hi
  intro p h
  rcases h with h | h
  · rw [show Partial16.outOf d = G m + BitVec.ofNat 64 32 from hdi] at h
    rw [inRange_iff (by rw [g_add hg (by omega)]; omega), g_add hg (by omega)] at h
    exact covG hpre p (by omega) (by omega)
  · have hz : (Partial16.zoneOf d).toNat = (G m).toNat - 128 := by
      unfold Partial16.zoneOf
      rw [hsp, toNat_below (by rw [g_add hg (by omega)]; omega), g_add hg (by omega)]
      omega
    rw [inRange_iff (by omega), hz] at h
    exact .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- `mul_unreduced`'s window: its output at frame byte 288. -/
theorem mWin {m : MachineData} (hpre : Pre m) {d : MachineData} (hdi : d.regs.get64 .rdi = G m + BitVec.ofNat 64 288) :
    ∀ p, MulUnreduced.Wt d p → Wt m p := by
  have hg := geo hpre.kLo hpre.kNw
  have := hg.g; have := hg.t; have := hg.lo; have := hg.hi
  intro p h
  rw [show MulUnreduced.Wt d = InRange (G m + BitVec.ofNat 64 288) 256 from by
    rw [MulUnreduced.Wt, MulUnreduced.outOf, hdi]] at h
  rw [inRange_iff (by rw [g_add hg (by omega)]; omega), g_add hg (by omega)] at h
  exact covG hpre p (by omega) (by omega)

omit [XHostV] in
/-- `reduce`'s window: the output. -/
theorem rWin {m : MachineData} {d : MachineData} (hdi : d.regs.get64 .rdi = outOf m) :
    ∀ p, AccReduce.Wt d p → Wt m p := by
  intro p h
  rw [show AccReduce.Wt d = InRange (outOf m) 128 from by rw [AccReduce.Wt, AccReduce.outOf, hdi]] at h
  exact .inl h

end

end X86.Pilot.SplitEqLanes
