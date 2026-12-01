module

public import X86.Pilot.NC24
public import X86.Cfg.SpecWHashManyKit

/-!
# `MerkleTree::from_leaves`' pool task, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the range's parents and the stack below the return address. The walks write the frame
below the return address (`covB`); `hash_many`'s window is chunk `i`'s parents and its stack (`hmWin`). Each walk's
writes by a fresh decision.
-/

namespace X86.Pilot.NC24Walks

open X86.Sym X86.Code.F.New_call_de135192

@[expose] public section

theorem wE_w : allWithin (run code jumps cuts 0 SE) [(0, 0, 80)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps cuts 29 SH) [(0, 0, 80)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps cuts 57 SB) [] = true := by decide +kernel

end

end X86.Pilot.NC24Walks

namespace X86.Pilot.NC24

open X86.Sym

@[expose] public section

/-- What every step may write: the range's parents, the stack below the return address (`Wr m (eOf m)`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun q =>
  InRange (pptr m + BitVec.ofNat 64 (32 * (wd m * sOf m))) (outN m (eOf m)) q ∨ InRange (K m) 3104 q

variable [XHostV]

/-- The frame below the return address. -/
theorem covB {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (B m).toNat + 0 ≤ q.toNat → q.toNat < (B m).toNat + 80 → Wt m q := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- `hash_many`'s window: chunk `i`'s parents, its stack below the task's frame. -/
theorem hmWin {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d : MachineData}
    (hT : (HashMany.T d).toNat = (rspOf m).toNat - 3104) :
    ∀ p, InRange (outA m i 0) (32 * cnt m i) p ∨ InRange (HashMany.T d) 3024 p → Wt m p := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  intro p h
  rcases h with h | h
  · have hw : Wr m (i + 1) p := wr_succ hpre h1 h2 (.inr h)
    rcases hw with hw | hw
    · refine .inl (hw.mono ?_)
      have : wd m * (i + 1) ≤ wd m * eOf m := Nat.mul_le_mul_left _ h2
      unfold outN
      omega
    · exact .inr hw
  · refine .inr ?_
    rw [inRange_iff (by omega_only [hT, g2, g3])] at h
    rw [inRange_iff (by omega_only [g0, g2, g3]), g0]
    omega_only [h, hT, g2]

end

end X86.Pilot.NC24
