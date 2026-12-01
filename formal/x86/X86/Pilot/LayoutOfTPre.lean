module

public import X86.Pilot.LayoutOfFinDefs

/-!
# `cpu::layout::layout_of`: the turn's precondition and the contract from the parts under it

`TPre`: `KECCAK`'s flush array below `2^32` (its address is loaded as a 32-bit immediate) and each static flush's
push and pulled coordinates valid for `coord_at` on its table's row (`TableOk`: every column below the table's
width). `TurnOkT`, one table under `Pre ∧ TPre`; `spec_ofT`, the contract from the entry, the tables, `col_kappas`
and the rest.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

section
variable [XHostV]

/-- **The turn's precondition**: `KECCAK`'s flush array below `2^32`, each flush's push and pulled coordinates
valid for `coord_at` on its table's row. -/
def TPre (m : MachineData) : Prop :=
  (lab (flL 5)).toNat < 2 ^ 32 ∧ ∀ t < 6, ∀ i < flN.getD t 0,
    (∀ c ∈ C.coordL (baseT t) ((flOf m t i).push.take (flOf m t i).len), TableOk (widths.getD t 0) (baseT t) c) ∧
      ∀ c ∈ C.coordL (baseT t) ((flOf m t i).pulled.take (flOf m t i).len), TableOk (widths.getD t 0) (baseT t) c

end

variable [XHostV] [AllocModel]

end

end X86.Pilot.LayoutOf
