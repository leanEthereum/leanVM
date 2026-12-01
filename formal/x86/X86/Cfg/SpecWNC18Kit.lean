module

public import X86.Pilot.NC18
public import X86.Cfg.SpecWLeavesKit

/-!
# `build_leaves`' pool task, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the range's rows and the stack below the return address. The frame walks write the frame
below the return address (`covF`), the rows' walks row `r` (`covRow`); `leaves`' window is its output and the stack
below its frame (`lvWin`). Each walk's writes by a fresh decision (`*_w`).
-/

namespace X86.Pilot.NC18Walks

open X86.Sym X86.Code.F.New_call_d408634f

@[expose] public section

theorem wA_w : allWithin (run code jumps cuts 0 SA) [(0, 0, 352)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps cuts 20 SR) [] = true := by decide +kernel
theorem wS_w : allWithin (run code jumps cuts 31 S31) [] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps cuts 46 S46) [] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps cuts 54 S54) [(0, 0, 352)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps cuts 65 S65) [(1, 0, 128)] = true := by decide +kernel
theorem wS2_w : allWithin (run code jumps cuts 81 S81) [] = true := by decide +kernel
theorem wF2_w : allWithin (run code jumps cuts 100 S100) [] = true := by decide +kernel
theorem wG2_w : allWithin (run code jumps cuts 108 S108) [(0, 0, 352)] = true := by decide +kernel
theorem wL_w : ∀ j < 8, allWithin (wL j) [(0, 0, 352), (4, 0, 128)] = true := by decide +kernel
theorem wC_w : ∀ j < 8, allWithin (wC j) [(0, 0, 352), (1, 0, 128)] = true := by decide +kernel

end

end X86.Pilot.NC18Walks

namespace X86.Pilot.NC18Model

open X86.Sym X86.Pilot.NC18Kit X86.Pilot.NC18Entry X86.Pilot.NC18Call

@[expose] public section

/-- What every step may write: the range's rows, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun q => InRange (outR m) (outN m) q ∨ InRange (K m) 1456 q

variable [XHostV]

/-- The frame below the return address. -/
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (B m).toNat + 0 ≤ q.toNat → q.toNat < (B m).toNat + 352 → Wt m q := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- Row `r` of the range. -/
theorem covRow {m : MachineData} (hpre : Pre m) {r : Nat} (h1 : loN m ≤ r) (h2 : r < hiN m) :
    ∀ q : BitVec 64, (rowP m r).toNat + 0 ≤ q.toNat → q.toNat < (rowP m r).toNat + 128 → Wt m q := by
  obtain ⟨-, -, -, e⟩ := mapRow hpre (Kept.refl _) h1 h2
  have o1 := hpre.oNw
  unfold NoWrap outN at o1
  refine fun q g1 g2 => .inl (inRange_of_nat o1 (by omega) ?_)
  unfold outN
  have : 128 * (r - loN m) + 128 ≤ 128 * (hiN m - loN m) := by omega
  omega

/-- `leaves`' window: its output at `B + 40`, the stack below its frame. -/
theorem lvWin {m : MachineData} (hpre : Pre m) :
    ∀ p, InRange (B m + BitVec.ofNat 64 40) 128 p ∨ InRange (B m - BitVec.ofNat 64 1104) 1104 p → Wt m p := by
  intro p h
  rcases h with h | h
  · exact .inr (inK hpre h (by omega))
  · rw [tK hpre] at h
    exact .inr (h.mono (by omega))

end

end X86.Pilot.NC18Model
