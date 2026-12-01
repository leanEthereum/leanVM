module

public import X86.Pilot.LayoutOfTurnS245a

/-!
# `cpu::layout::layout_of`: a count column's store, the walk

Back from a count column's `malloc(32)` (245) to the next column's head or past the last (`walk245`): `Coord::Col`'s
tag and column in the block, the element `{1, block, 1}` in the column's slot.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS U245 u245 st245 raxZ lastC)
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- A block not data memory misses a mapped one. -/
theorem nin_fresh {d : DataMem} {b a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (b + BitVec.ofNat 64 i) = none)
    (hm : Mapped d a k) : ∀ i < n, ¬InRange a k (b + BitVec.ofNat 64 i) := fun i hi hin => by
  obtain ⟨i', hi', he⟩ := in_off' hin
  have := hm i' hi'
  rw [← he, hf i hi] at this
  exact absurd this (by decide)

variable [XHostV] [AllocModel]

end

end X86.Pilot.LayoutOf
