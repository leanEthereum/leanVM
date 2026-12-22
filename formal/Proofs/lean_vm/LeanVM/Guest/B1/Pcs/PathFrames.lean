/-
  LeanVM.Guest.B1.Pcs.PathFrames

  `pcs_path` is sound with its siblings read off the shake calls' frames.
-/

module

public import LeanVM.Guest.B1.Pcs.PathSound
public import LeanVM.Guest.B1.Pcs.Walk
public import LeanVM.Guest.B1.Pcs.Shake

/-!
# `pcs_path`'s siblings, off the frames

`pcsPath_bodySound` takes the siblings of a walk and of a window's part as functions of the
callees' frames with two facts of them (`WalkSibs`, `PartSibs`). They hold of the window walk's
`pwSibs` (`pcsWalk_walked`) and of `shakeSibs` (`shake_part_call`):
**`pcsPath_bodySound_frames`**, `PathBodySound` at `pathWitnessOf pwSibs shakeSibs`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

public section

/-- The window walk's siblings, off its windows' frames. -/
theorem walkSibs_pwSibs : WalkSibs pwSibs := by
  intro C rd σ F hU leaf wins rec w c h d q hd hw
  exact pcsWalk_walked hU h hd hw

/-- A part's siblings, off its call's frame. -/
theorem partSibs_shakeSibs : PartSibs shakeSibs := by
  refine ⟨length_shakeSibs, ?_⟩
  intro rd C V hU a ha args rets h
  exact shake_part_call hU ha h

/-- **`pcs_path` is sound at a frame, its siblings read off the shake calls' frames.** -/
theorem pcsPath_bodySound_frames : PathBodySound (pathWitnessOf pwSibs shakeSibs) :=
  pcsPath_bodySound walkSibs_pwSibs partSibs_shakeSibs

end

end LeanVM.Guest.B1.Pcs
