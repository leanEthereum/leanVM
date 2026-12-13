/-
  Guest.Located.Basic

  The guest's located call relation: a call runs at a frame the run from `(g^0, 1)` entered.
-/

module

public import Guest.Glob
public import Guest.CheckSound

/-!
# The located relation

A located call (`Check.RL coreProgram L certOf (Check.EnteredAt glob L)`, `RLg L`
here) runs at a frame `g^a` of the memory, `a < 2^κ` (`Check.InMem`), entered on the run from
`(g^0, 1)`, under its certificate's valuation there.

* `rlg_le_rel`: the located relation lies below `coreProgram.Rel`; on a valid execution it unfolds
  along the replayed frame map (`Located.unfoldsV_replay`, `Located/ReplayUnfolds.lean`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
  Common.Parameters
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **The guest's located call relation** on the memory `L`. -/
noncomputable abbrev RLg {κ : ℕ} (L : MemoryImage κ) : CallRel :=
  RL coreProgram L certOf (EnteredAt glob L)

/-- The located relation lies below the relation. -/
theorem rlg_le_rel {κ : ℕ} (L : MemoryImage κ) :
    CallRel.Le (RLg L) (coreProgram.Rel L.read) :=
  relL_le_rel coreProgram

end
end LeanVM.Guest.Located
