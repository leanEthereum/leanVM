module

public import X86.Pilot.LayoutOfMidKit

/-!
# `cpu::layout::layout_of`: the first `table_blocks` call as the calls' state

`TB1` (the flushes' and the count columns' state at the first call) as `TBc` with no side done (`tb1c`): the body's
blocks read through `YM` (their bytes data memory at the turn's base, so off the row and the `Vec<Vec<Coord>>`
buffers, which are fresh at it), the three `Vec<Vec<Coord>>`s as `VVY`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem hv_hs3 (m : MachineData) {d : DataMem} {p : BitVec 64} {n : Nat}
    (h144 : word d (F m + 144#64) = BitVec.ofNat 64 n) (h152 : word d (F m + 152#64) = p)
    (h504 : word d (F m + 504#64) = BitVec.ofNat 64 n) (h512 : word d (F m + 512#64) = p) :
    ∀ i < 3, ∃ h ∈ hs3 m, capAt d h = capAt d (hv m i) ∧ ptrAt d h = ptrAt d (hv m i) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨F m + 32#64, by simp [hs3], rfl, rfl⟩
  · exact ⟨F m + 80#64, by simp [hs3], rfl, rfl⟩
  · refine ⟨F m + 504#64, by simp [hs3], ?_, ?_⟩
    · unfold capAt; rw [h504]; exact (congrArg BitVec.toNat h144).symm
    · show word d (F m + 504#64 + BitVec.ofNat 64 8) = word d (F m + BitVec.ofNat 64 144 + BitVec.ofNat 64 8)
      rw [off2, off2]
      exact h512.trans h152.symm

end

end X86.Pilot.LayoutOf
