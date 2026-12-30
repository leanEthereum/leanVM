/-
  LeanVM.Guest.Compiled.Cpl.Heads

  The kernel's checks of the heads of the guest's placed functions.
-/

module

public import LeanVM.Compiler.Sound.OfCheck
public import LeanVM.Guest.Compiled.Cpl.At
public import LeanVM.Guest.Compiled.Piece.Tables

/-!
# The heads of the guest's placed functions

`guest_heads` and `guest_loopNames` read every core body, so they are apart from the proofs that use them. The first
is checked in two parts, cut at entry `headCut`: one evaluation exceeds a module's memory cap.
-/

set_option Elab.async false

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- Where the check of the heads is cut. -/
def headCut : ℕ := 300

set_option maxRecDepth 100000 in
theorem guest_heads_take : headsAll (guestTraced.take headCut) (guestPlaced.take headCut) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem guest_heads_drop : headsAll (guestTraced.drop headCut) (guestPlaced.drop headCut) = true := by
  decide +kernel

/-- **The heads of the guest's functions**: their names, frame sizes and closing returns, no call of `main`, and as many
values at every `return` as return cells. -/
theorem guest_heads : headsAll guestTraced guestPlaced = true :=
  headsAll_of_cut guest_heads_take guest_heads_drop

set_option maxRecDepth 100000 in
/-- **A function is a loop helper exactly when named one.** -/
theorem guest_loopNames : guestTraced.all (fun tf => isLoopName tf.name == tf.core.loop) = true := by
  decide +kernel

end
end LeanVM.Guest.Compiled.Cpl
