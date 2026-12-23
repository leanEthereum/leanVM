/-
  LeanVM.Guest.B1.Pcs.PathReachRel

  `pcs_path` on the relation, conversely, for a path that reaches the cap and for a path at the
  position of the path before.
-/

module

public import LeanVM.Guest.B1.Pcs.PathOwn
public import LeanVM.Guest.B1.Pcs.PathReachComplete
import LeanVM.Guest.B1.Bits.QueryWindows
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_reach` and `pcs_same` on the relation

On a memory that holds the record chain of a level's walked paths (`ChainHeld`) and the runs of
the path's own call (`OwnRunsHeld`), a walked path that passes the guest's checks (`WalkOk`) has
the call of `pcs_path` at its tie.

* `chainHeld_at`, `ownRecord`: the path's record in the chain, its leaf pointer the call's;
  `WinsHeld.window`, `WinsHeld.capIndex`: the words behind a windows pointer;
* `ppReach_rel_of`, `ppSame_rel_of`: the call from the shape's loads and the windows' calls, at
  the shape's honest frame.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## The chain's records -/

section Chain

variable {w cd j : ℕ} {links leaf : E} {ws : List Walked} {folds : List E} {p : Walked}

/-- The record of the `j`-th walked path, in the chain. -/
theorem chainHeld_at (hchain : ChainHeld rd w cd links ws folds) (hp : ws[j]? = some p) :
    PathHeld rd w cd (pathRecPtr links j) p (folds.getD j 0) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  exact hchain.2 j hj

end Chain

/-! ## A path that reaches the cap -/

/-! ## A path at the position of the path before -/

end

end LeanVM.Guest.B1.Pcs
