module

public import X86.Pilot.LayoutOfKappaDefs

/-!
# `cpu::layout::layout_of`: block 56 with its base

`At56` alone forgets where the kappas' block came from: the body's arrays are bytes fresh at the entry and data
memory now, which the kappas' block also is, so freeing it could not be shown to keep them. `At56'` adds the memory
`d0` of block 42 (`KFix`), at which the kappas' block was not data memory. `FinOk'` is `FinOk` from `At56'`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

/-- **Block 56 with its base**: `At56`, and a memory `d0` that `KFix` holds from, the kappas' block fresh at it. -/
structure At56' (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  at56 : At56 k m st
  base : ∃ d0, KFix m d0 st ∧ ∀ i < 16 * nCols, d0.get? (reg st.data .rbp + BitVec.ofNat 64 i) = none

/-- `col_kappas` to block 56 with its base. -/
def KappaOk' (k : Nat) : Prop := ∀ m, Pre m → ∀ st, At42 k m st → Eventually stepX (At56' k m) st

/-- `placements_of`, the shape and the result, from block 56 with its base. -/
def FinOk' (k : Nat) : Prop := ∀ m, Pre m → ∀ st, At56' k m st → Eventually stepX (Ret m) st

/-- **The contract** from the entry, the tables, `col_kappas` and the rest, with block 56's base. -/
theorem spec_of' {k : Nat} (he : EntryOk k) (ht : TurnOk k) (hk : KappaOk' k) (hf : FinOk' k) :
    Spec (Host.addrOf k) Pre Post := fun m hpre =>
  (he m hpre).bind fun st h => (loop ht hpre 6 0 st rfl h).bind fun st h =>
    (hk m hpre st h).bind fun st h => hf m hpre st h

end

end X86.Pilot.LayoutOf
