/-
  LeanVM.Guest.B1.Gkr.VbgBound

  `verify_bus_gkr`'s words bound (`vbgBound`) and its parts, as definitions only.
-/

module

public import LeanVM.Guest.B1.Gkr.Vbg
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_bus_gkr`'s words

The definitions of `vbgBound` (`Gkr/VbgPlaced`'s `verify_bus_gkr_completeAtTB` proves it), apart
from the completeness chain so that the budget can cite them: `vbgSizes` (the buffers, from the
guest's constants) and `vbgBound`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- The buffers' sizes, in allocation order: `layers` (`LAYER_SLOTS` words a slot, binary layers
`0` to `depth + 1`), `gkr_sizes` (`2 COUNT_BITS`), the round records (`ROUND_SLOTS` words each), the
point rows (rows `0` to `depth / 2 + 1`, `MU_CAP` words each), the tables `depth_odd`,
`four_bounds`, `four_rem` (`COUNT_BITS` each), the last slot's values (`N_GKR_TREES`). -/
def vbgSizes (depth : ℕ) : List ℕ :=
  [guest_const% LAYER_SLOTS * (depth + 2), 2 * guest_const% COUNT_BITS,
    guest_const% ROUND_SLOTS * gkRecCount depth, (depth / 2 + 2) * guest_const% MU_CAP,
    guest_const% COUNT_BITS, guest_const% COUNT_BITS, guest_const% COUNT_BITS, guest_const% N_GKR_TREES]

/-- `verify_bus_gkr`'s words: its frame, its buffers, the radix-four layers' call tree
(`gkr_layers__L{o}`, at most `KL` words) and `verify_bus_gkr_loop0`'s run (`depth` iterations of at
most `K8` words and its one phantom frame). -/
noncomputable def vbgBound (fs : FnId → ℕ) (KL K8 depth : ℕ) : ℕ :=
  fs fn_idx% «verify_bus_gkr» + (vbgSizes depth).sum +
    (KL + (depth * K8 + fs fn_idx% «verify_bus_gkr_loop0»))

end
end LeanVM.Guest.B1.Tables
