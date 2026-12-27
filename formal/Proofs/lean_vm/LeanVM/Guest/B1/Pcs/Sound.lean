/-
  LeanVM.Guest.B1.Pcs.Sound

  `verify_lean_pcs_statement` is sound, its claims and opening proofs read off the frames.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenSound
import LeanVM.Guest.B1.Pcs.ShapeFn
import LeanVM.Guest.B1.Pcs.ClaimRole
import LeanVM.Guest.B1.Pcs.Statement
import LeanVM.Guest.B1.Pcs.TreeSound
import LeanVM.Guest.B1.Pcs.QueriesSound

/-!
# The leanPCS statement's check, soundly

The assembly (`StatementSound.lean`, `OpenSound.lean`) takes four roles of the functions it calls
(`Callees`). Each is a proved theorem:

* `claim`: `pcs_claim_sound` (`ClaimRole.lean`);
* `statement`: `pcs_statement_sound` (`Statement.lean`);
* `tree`: `treeSoundW` (`TreeSound.lean`) on `pcs_queries_soundW` (`QueriesSound.lean`);
* `shape`: `pcs_shape_sound` (`ShapeFn.lean`).

So **`pcsSoundW : PcsSoundW pcsWitOf`**, what `main`'s soundness takes of a raw leanPCS statement's
check.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1

public section

/-- **The callees' roles hold**, under a call relation below the program's that unfolds at a frame
map. -/
theorem callees_of {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) : Callees rd C V where
  claim := fun _ _ _ _ _ _ hc ↦ pcs_claim_sound (hle _ _ _ hc)
  statement := fun _ _ _ _ hc ↦ pcs_statement_sound (hle _ _ _ hc)
  tree := fun _ _ h16 h32 hi ↦ treeSoundW h16 h32 hi hU hle (pcs_queries_soundW h16 h32 hi hU hle)
  shape := fun i hi _ _ hc ↦ pcs_shape_sound hi (by
    rw [List.getD_eq_getElem _ _ hi]
    exact hle _ _ _ hc)

/-- **`verify_lean_pcs_statement` is sound, its claims and opening proofs read off the frames**
(`pcsWitOf`). -/
theorem pcsSoundW : PcsSoundW pcsWitOf :=
  pcsSoundW_of_callees fun _ _ _ hU hle _ ↦ callees_of hU hle

end
end LeanVM.Guest.B1.Pcs
