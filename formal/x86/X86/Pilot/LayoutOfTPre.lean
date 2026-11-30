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
variable [XHost]

/-- **The turn's precondition**: `KECCAK`'s flush array below `2^32`, each flush's push and pulled coordinates
valid for `coord_at` on its table's row. -/
def TPre (m : MachineData) : Prop :=
  (lab (flL 5)).toNat < 2 ^ 32 ∧ ∀ t < 6, ∀ i < flN.getD t 0,
    (∀ c ∈ C.coordL (baseT t) ((flOf m t i).push.take (flOf m t i).len), TableOk (widths.getD t 0) (baseT t) c) ∧
      ∀ c ∈ C.coordL (baseT t) ((flOf m t i).pulled.take (flOf m t i).len), TableOk (widths.getD t 0) (baseT t) c

end

variable [XHost] [AllocModel]

/-- **One table** under the turn's precondition. -/
def TurnOkT (k : Nat) : Prop :=
  ∀ m, Pre m → TPre m → ∀ t st, AtL3 k m t st →
    Eventually stepX (fun st' => (t + 1 < 6 ∧ AtL3 k m (t + 1) st') ∨ (t + 1 = 6 ∧ At42 k m st')) st

/-- The tables' loop under the turn's precondition. -/
theorem loopT {k : Nat} (ht : TurnOkT k) {m : MachineData} (hpre : Pre m) (htp : TPre m) :
    ∀ n t st, t + n = 6 → AtL3 k m t st → Eventually stepX (At42 k m) st
  | 0, t, _, hn, h => absurd h.t6 (by omega)
  | n + 1, t, st, hn, h => (ht m hpre htp t st h).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact loopT ht hpre htp n (t + 1) st' (by omega) h'
    · exact .done _ h'

/-- **The contract** under the turn's precondition, from its parts. -/
theorem spec_ofT {k : Nat} (he : EntryOk k) (ht : TurnOkT k) (hk : KappaOk' k) (hf : FinOk' k) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ TPre m) Post := fun m ⟨hpre, htp⟩ =>
  (he m hpre).bind fun st h => (loopT ht hpre htp 6 0 st rfl h).bind fun st h =>
    (hk m hpre st h).bind fun st h => hf m hpre st h

end

end X86.Pilot.LayoutOf
