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

open X86.Sym X86.Code.F.New_call_31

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
theorem wD2_w : allWithin (run code jumps [266, 228, 174, 316] 234 SD2) [(0, 0, 2816)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 266 SI) [(0, 0, 2816)] = true := by decide +kernel
theorem wI2_w : allWithin (run code jumps [284, 297] 276 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wF1_w : allWithin (run code jumps [] 316 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wF2_w : allWithin (run code jumps [] 327 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wF3_w : allWithin (run code jumps [24, 334] 331 SM) [(0, 0, 2816)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 334 SX) [] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [284, 297] 284 SB) [(0, 0, 2816)] = true := by decide +kernel
theorem wV_w : ∀ k < 8, allWithin (wV k) [(0, 0, 2816)] = true := by decide +kernel
theorem wV3_w : ∀ k < 8, allWithin (wV3 k) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w0 : ∀ c0 < 8, allWithin (wO (8 * 0 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w1 : ∀ c0 < 8, allWithin (wO (8 * 1 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w2 : ∀ c0 < 8, allWithin (wO (8 * 2 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w3 : ∀ c0 < 8, allWithin (wO (8 * 3 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w4 : ∀ c0 < 8, allWithin (wO (8 * 4 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w5 : ∀ c0 < 8, allWithin (wO (8 * 5 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w6 : ∀ c0 < 8, allWithin (wO (8 * 6 + c0)) [(0, 0, 2816)] = true := by decide +kernel
theorem wO_w7 : ∀ c0 < 8, allWithin (wO (8 * 7 + c0)) [(0, 0, 2816)] = true := by decide +kernel

theorem wO_w : ∀ c0 < 64, allWithin (wO c0) [(0, 0, 2816)] = true := fun c0 h => by
  have e : c0 = 8 * (c0 / 8) + c0 % 8 := by omega
  have hq : c0 / 8 < 8 := by omega
  have hr : c0 % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [e]
  generalize c0 / 8 = q at hq
  generalize c0 % 8 = r at hr
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wO_w0 r hr
  · exact wO_w1 r hr
  · exact wO_w2 r hr
  · exact wO_w3 r hr
  · exact wO_w4 r hr
  · exact wO_w5 r hr
  · exact wO_w6 r hr
  · exact wO_w7 r hr

end

end X86.Pilot.LiftWalks

namespace X86.Pilot.LiftModel

open X86.Sym

@[expose] public section

/-- What every step may write: the range's output blocks, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outV m (sOf m)) (1024 * (eOf m - sOf m)) p ∨ InRange (T m) 2912 p

variable [XHost]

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
