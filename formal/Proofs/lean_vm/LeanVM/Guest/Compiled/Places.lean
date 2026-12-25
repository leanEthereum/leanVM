/-
  LeanVM.Guest.Compiled.Places

  The places of the guest's values, and the guest world's
  valuation by them.
-/

module

public import LeanVM.Guest.Compiled.Cpl.Placed

/-!
# The guest's places

`gLocs g` is the places of function `g`'s values in the guest's placed functions (`guestPlaced`):
every guest world on them places as it does, and its valuation of `g` at `fp` is the valuation by
`gLocs g` (`vf_eq`).
-/

namespace LeanVM.Guest.Compiled

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **The places of the guest function `g`'s values.** -/
noncomputable def gLocs (g : FnId) : VMap Loc := Cpl.W0.locs g

/-- The guest world's valuation of `g` at `fp` is the valuation by `gLocs g`. -/
theorem vf_eq {κ : ℕ} {L : MemoryImage κ} {U : FnId → List E → Prop} (g : FnId) (fp : K) :
    (guestWorld Cpl.guestPlaced GuestPiece.slotsG L U).vf g fp = valP L fp (gLocs g) := rfl

end
end LeanVM.Guest.Compiled
