module

public import X86.Cfg.SpecWNC7Kit2

/-!
# The Keccak permutation's pool task, every step's writes confined: a block's range

A range of a block allocated since the entry is in the window.
-/

@[expose] public section

namespace X86.Pilot.NC7Inv1

open X86.Sym X86.Alloc X86.AllocModel

variable [AllocModel]

/-- A block allocated since the entry. -/
theorem blkIn7 {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) :
    ∀ q, InRange p n q → Wt m q := fun q h => by
  have hn := hb.nw
  unfold NoWrap at hn
  rw [inRange_iff hn] at h
  exact covBlk7 (lo := 0) (hi := n) hb (Nat.le_refl _) q (by omega) h.2

end X86.Pilot.NC7Inv1
