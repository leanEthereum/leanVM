module

public import LeanVM.Cost.Bounds.Basic
public import LeanVM.Cost.DecoderSpec

/-!
# The decoder program's inclusions the budget's proof uses

`includes` on the decoder's top's list of bodies (a membership proof per body) takes about a second
each: each inclusion the budget's proof (`Budget.lean`) uses is a lemma of its own, here, for any
program holding the top's bodies (the value-form decoder program and the flat one).
-/

namespace LeanVM.Cost.Bounds.Guest

open LeanVM.Cost LeanVM.Cost.Decoder

public section

variable (P : MachineProgram)

theorem includes_budget_readerClosure (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopTablesC.lam0.costDeps := by
  have := hP
  includes

theorem includes_budget_discreteLogWith (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.discreteLogWithC.costDeps := by
  have := hP
  includes

theorem includes_budget_powBelow (hP : Includes P decTopC.costDeps) :
    Includes P powBelowC.costDeps := by
  have := hP
  includes

theorem includes_budget_preTestLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopStatesC.lam1.costDeps := by
  have := hP
  includes

theorem includes_budget_preTestAt (hP : Includes P decTopC.costDeps) :
    Includes P preTestAtC.costDeps := by
  have := hP
  includes

theorem includes_budget_entryArrayT (hP : Includes P decTopC.costDeps) :
    Includes P entryArrayTC.costDeps := by
  have := hP
  includes

theorem includes_budget_getPc (hP : Includes P decTopC.costDeps) :
    Includes P getPcC.costDeps := by
  have := hP
  includes

theorem includes_budget_frameAtA (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.frameAtAC.costDeps := by
  have := hP
  includes

theorem includes_budget_frameFpA (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.frameFpAC.costDeps := by
  have := hP
  includes

theorem includes_budget_mainValLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopStatesC.lam0.costDeps := by
  have := hP
  includes

theorem includes_budget_mainVal (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.mainValC.costDeps := by
  have := hP
  includes

theorem includes_budget_decWitN (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decWitNC.costDeps := by
  have := hP
  includes

theorem includes_budget_frameLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopFramesC.lam0.costDeps := by
  have := hP
  includes

theorem includes_budget_xmssLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopFramesC.lam1.costDeps := by
  have := hP
  includes

theorem includes_budget_sphincsLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopFramesC.lam2.costDeps := by
  have := hP
  includes

theorem includes_budget_cursorLam (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.decTopFramesC.lam3.costDeps := by
  have := hP
  includes

theorem includes_budget_gLogD (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.gLogDC.costDeps := by
  have := hP
  includes

theorem includes_budget_cursorLength (hP : Includes P decTopC.costDeps) :
    Includes P cursorLengthC.costDeps := by
  have := hP
  includes

theorem includes_budget_preTable (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.preTableC.costDeps := by
  have := hP
  includes

theorem includes_budget_pcTableT (hP : Includes P decTopC.costDeps) :
    Includes P Decoder.pcTableTC.costDeps := by
  have := hP
  includes

end

end LeanVM.Cost.Bounds.Guest
