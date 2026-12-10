/-
  LeanVM.Guest.Located.Basic

  The guest's located call relation: a call runs at a frame the run from `(g^0, 1)` entered.
-/

module

public import LeanVM.Guest.Glob
public import LeanVM.Guest.CheckSound

/-!
# The located relation

A located call (`Check.RL coreProgram L certOf (Check.EnteredAt glob L free)`, `RLg L free`
here) runs at a frame `g^a` of the memory, `a < 2^κ` (`Check.InMem`), entered on the run from
`(g^0, 1)` with the hinted values `free`, under its certificate's valuation there.

* `rlg_le_rel`: the located relation lies below `coreProgram.Rel`; on a valid execution it unfolds
  along the replayed frame map (`Located.unfoldsV_replay`, `Located/ReplayUnfolds.lean`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- **The guest's located call relation** on the memory `L` and the hinted values `free`. -/
noncomputable abbrev RLg {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) : CallRel :=
  RL coreProgram L certOf (EnteredAt glob L free)

/-- The located relation lies below the relation. -/
theorem rlg_le_rel {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) :
    CallRel.Le (RLg L free) (coreProgram.Rel L.read) :=
  relL_le_rel coreProgram

end
end LeanVM.Guest.Located
