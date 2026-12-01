module

public import X86.Pilot.LeavesSpec
public import X86.Cfg.SpecWNC15Kit
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWPartial
public import X86.Cfg.SpecWXmulXAtF128
public import X86.Cfg.SpecWMemcpy

/-!
# `leaf::leaves`, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the output and the stack below the return address. The prologue writes the saves
(`covSA`), the other walks the frame (`covF`), the first exit and the last copy the output (`covOut`); a callee's window
is frame bytes (`fbW`, `rspW`). Each walk's writes by a fresh decision (`*_w`).
-/

namespace X86.Pilot.LeavesWalks

open X86.Sym X86.Code.F.Leaves_4f5325c5

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [41, 320] 10 SP) [(0, 0, 1024), (2, 0, 128)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 41 SH) [(0, 0, 1024)] = true := by decide +kernel
theorem wQc_w : allWithin (run code jumps [118, 160] 41 SHq) [(0, 0, 1024)] = true := by decide +kernel
theorem wQp_w : allWithin (run code jumps [118, 215] 41 SHq) [(0, 0, 1024)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [78, 118, 160, 215] 41 SHf) [(0, 0, 1024)] = true := by decide +kernel
theorem wA2_w : allWithin (run code jumps [85] 78 SA2) [] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [] 85 SB) [(0, 0, 1024)] = true := by decide +kernel
theorem wCQ_w : allWithin (run code jumps [] 216 SQ) [(0, 0, 1024)] = true := by decide +kernel
theorem wP1_w : allWithin (run code jumps [] 161 SP1) [(0, 0, 1024)] = true := by decide +kernel
theorem wP2_w : allWithin (run code jumps [] 176 SP2) [(0, 0, 1024)] = true := by decide +kernel
theorem wI2_w : allWithin (run code jumps [] 119 SI2) [(0, 0, 1024)] = true := by decide +kernel
theorem wI3_w : allWithin (run code jumps [] 148 SI3) [(0, 0, 1024)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [41] 235 SM) [(0, 0, 1024)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [] 291 SR) [(0, 0, 1024)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [320] 312 SC) [(1, 0, 128)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 320 SX) [] = true := by decide +kernel

end

end X86.Pilot.LeavesWalks

namespace X86.Pilot.LeavesModel

open X86.Sym X86.Pilot.LeavesInv

@[expose] public section

/-- What every step may write: the output, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outP m) 128 p ∨ InRange (T m) 1104 p

variable [XHostV]

/-- The frame. -/
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (FB m).toNat + 0 ≤ q.toNat → q.toNat < (FB m).toNat + 1024 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := LeavesGeo.geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The saves. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := LeavesGeo.geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The output. -/
theorem covOut {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (outP m).toNat + 0 ≤ q.toNat → q.toNat < (outP m).toNat + 128 → Wt m q := by
  have oN := hpre.oNw
  unfold NoWrap at oN
  exact fun q h1 h2 => .inl (inRange_of_nat oN (by omega) h2)

/-- Frame bytes `[o, o + n)`. -/
theorem fbW {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 1024) {a : BitVec 64}
    (ha : a = FB m + BitVec.ofNat 64 o) : ∀ p, InRange a n p → Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := LeavesGeo.geo hpre
  intro p hp
  have e := LeavesGeo.fb_add hpre (o := o) (by omega)
  rw [ha, inRange_iff (by omega), e] at hp
  exact covF hpre p (by omega) (by omega)

/-- Bytes `[r - z, r - z + n)` of the frame, below a callee's RSP at frame byte `r`. -/
theorem rspW {m : MachineData} (hpre : Pre m) {d : MachineData} {r z n : Nat}
    (hr : rspOf d = FB m + BitVec.ofNat 64 r) (hz : z ≤ r) (h : r - z + n ≤ 1024) :
    ∀ p, InRange (rspOf d - BitVec.ofNat 64 z) n p → Wt m p := by
  refine fbW hpre h ?_
  have e : BitVec.ofNat 64 r = BitVec.ofNat 64 (r - z) + BitVec.ofNat 64 z := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hz]
  rw [hr, e, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end

end X86.Pilot.LeavesModel
