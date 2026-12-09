/-
  LeanVM.Guest.Located.Basic

  The guest's located call relation: a call runs at a frame the run from `(g^0, 1)` entered.
-/

module

public import LeanVM.Guest.Glob
public import LeanVM.Guest.CheckSound

/-!
# The located relation

A located call (`Check.RL coreProgram L R certOf (Check.EnteredAt glob L R)`, `RLg L R` here)
runs at a frame `g^a` of the memory, `a < 2^κ` (`Check.InMem`), entered on the run from
`(g^0, 1)`, under its certificate's valuation there, the `KECCAK` table `R` read through its reader
(`Check.rdG`).

* `rlg_le_rel`: the located relation lies below `coreProgram.Rel`; on a valid execution it unfolds
  along the replayed frame map (`Located.unfoldsV_replay`, `Located/ReplayUnfolds.lean`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- **The guest's located call relation** on the memory `L` and the `KECCAK` table `R`. -/
noncomputable abbrev RLg {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) : CallRel :=
  RL coreProgram L R certOf (EnteredAt glob L R)

/-- The located relation lies below the relation. -/
theorem rlg_le_rel {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) :
    CallRel.Le (RLg L R) (coreProgram.Rel (rdG L R)) :=
  relL_le_rel coreProgram

end
end LeanVM.Guest.Located
