/-
  LeanVM.Guest.Located.Basic

  The guest's located call relation: a call runs at a frame the run from `(g^0, 1)` entered.
-/

module

public import LeanVM.Guest.Compiled.End
public import LeanVM.Guest.Compiled.Cpl.Placed

/-!
# The located relation

A located call (`RLg L`, the back end's located relation `World.C` of the guest's world
`guestW L`) runs at a frame `g^a` of the memory, `a < 2^κ` (`Compiler.InMem`), entered on the run
from `(g^0, 1)`, under the valuation by the back end's places there (`World.vf`).

* `RLg_eq`: the located relation is `coreProgram`'s, located by the world's valuation and entries.
* `rlg_le_rel`: the located relation lies below `coreProgram.Rel`; on a valid execution it unfolds
  along the replayed frame map (`Located.unfoldsV_replay`, `Located/ReplayUnfolds.lean`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **The guest's world on the memory `L`**: the back end's compilation of the guest, its callers'
preconditions `guestUc` (`guestU` and the loop helpers' constant parameters). -/
noncomputable abbrev guestW {κ : ℕ} (L : MemoryImage κ) : Compiler.World κ :=
  Compiled.guestEnd Compiled.Cpl.guestPlaced Compiled.GuestPiece.slotsG L

/-- **The guest's located call relation** on the memory `L`. -/
noncomputable abbrev RLg {κ : ℕ} (L : MemoryImage κ) : CallRel := (guestW L).C

/-- `main`'s valuation at its frame `fp = 1`. -/
noncomputable def mainVal {κ : ℕ} (L : MemoryImage κ) : Val := (guestW L).vf 1 1

/-- The located relation is `coreProgram`'s, located by the guest world's valuation and entries. -/
theorem RLg_eq {κ : ℕ} (L : MemoryImage κ) :
    RLg L = coreProgram.RelL L.read (guestW L).vf (guestW L).Entered := by
  show Core.Program.RelL _ _ _ _ = _
  rw [Compiled.guestWorld_core]
  rfl

/-- The located relation lies below the relation. -/
theorem rlg_le_rel {κ : ℕ} (L : MemoryImage κ) : CallRel.Le (RLg L) (coreProgram.Rel L.read) :=
  RLg_eq L ▸ relL_le_rel coreProgram

end
end LeanVM.Guest.Located
