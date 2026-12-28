/-
  LeanVM.Guest.B1.LeanPcs.Sound

  `verify_lean_pcs_statement` is sound, its claims and opening proofs read off the frames.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenSound
import LeanVM.Guest.B1.LeanPcs.ShapeFn
import LeanVM.Guest.B1.LeanPcs.ClaimRole
import LeanVM.Guest.B1.LeanPcs.Statement
import LeanVM.Guest.B1.LeanPcs.TreeSound
import LeanVM.Guest.B1.LeanPcs.QueriesSound

/-!
# The leanPCS statement's check, soundly

The assembly (`StatementSound.lean`, `OpenSound.lean`) takes four roles of the functions it calls
(`Callees`). `callees_of` proves them, so `leanPcsSoundW : LeanPcsSoundW leanPcsWitOf`, what
`main`'s soundness takes of a raw leanPCS statement's check.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1

public section

/-- **The callees' roles hold**, under a call relation below the program's that unfolds at a frame
map, on a memory image a grind can run on. -/
theorem callees_of {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hG : GrindImage rd) : Callees rd C V where
  claim := fun _ _ _ _ _ _ hc ↦ lean_pcs_claim_sound (hle _ _ _ hc)
  statement := fun _ _ _ _ _ hc ↦ lean_pcs_statement_sound hG _ _ _ _ _ (hle _ _ _ hc)
  tree := fun _ _ h16 h32 hi ↦ treeSoundW h16 h32 hi hU hle (lean_pcs_queries_soundW h16 h32 hi hU hle)
  shape := fun i hi _ _ hc ↦ lean_pcs_shape_sound hi (by
    rw [List.getD_eq_getElem _ _ hi]
    exact hle _ _ _ hc)

/-- **`verify_lean_pcs_statement` is sound, its claims and opening proofs read off the frames**
(`leanPcsWitOf`). -/
theorem leanPcsSoundW : LeanPcsSoundW leanPcsWitOf :=
  leanPcsSoundW_of_callees fun _ _ _ hU hle hG ↦ callees_of hU hle hG

end
end LeanVM.Guest.B1.LeanPcs
