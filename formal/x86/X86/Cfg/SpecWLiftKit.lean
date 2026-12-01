module

public import X86.Pilot.LiftSpec
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWFieldMul
public import X86.Cfg.SpecWLeaf

/-!
# `Terms::lift`'s pool task (`New_call_31`), every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the range's output blocks and the stack below the return address. The prologue writes the
saves (`covSA`), the other walks the frame (`covG`); a callee's window is in the frame (`lw_T`) or an output block.
Each walk's writes by a fresh decision (`*_w`).
-/

namespace X86.Pilot.LiftWalks

open X86.Sym X86.Code.F.New_call_95ffed1d

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [24, 334] 10 SP) [(0, 0, 2816)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 24 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wA_w : allWithin (run code jumps [39, 158] 30 SA) [(0, 0, 2816)] = true := by decide +kernel
theorem wQ_w : allWithin (run code jumps [52, 96] 39 SQ) [(0, 0, 2816)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [52, 96] 52 SC) [(0, 0, 2816)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [52, 96] 81 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps [109, 39, 158] 96 SG) [(0, 0, 2816)] = true := by decide +kernel
theorem wV2_w : allWithin (run code jumps [] 136 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wR0_w : allWithin (run code jumps [174, 316] 158 SR0) [(0, 0, 2816)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [228, 174, 316] 174 SR) [(0, 0, 2816)] = true := by decide +kernel
theorem wD1_w : allWithin (run code jumps [233] 228 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wV_w : ∀ k < 8, allWithin (wV k) [(0, 0, 2816)] = true := by decide +kernel
theorem wV3_w : ∀ k < 8, allWithin (wV3 k) [(0, 0, 2816)] = true := by decide +kernel
end

end X86.Pilot.LiftWalks

namespace X86.Pilot.LiftModel

open X86.Sym

@[expose] public section

/-- What every step may write: the range's output blocks, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outV m (sOf m)) (1024 * (eOf m - sOf m)) p ∨ InRange (T m) 2912 p

variable [XHostV]

/-- The frame. -/
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 2816 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := LiftGeo.geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The saves. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := LiftGeo.geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

end

end X86.Pilot.LiftModel
