/-
  Guest.Functions.Sig.SphincsObl

  The leanSPHINCS check's layers' calls at the guest's program: `spLayersAt_of_framesP` where
  `sp_layer` is found in `coreProgram`.
-/

module

public import Guest.Functions.Sig.SphincsEnd
public import Guest.CoreData
import Guest.Functions.Common.Find

/-!
# The layers' calls in the guest's program

`spLayersAt_of_frames`: under a call relation that unfolds at the frame map `V` in `coreProgram`,
the frame map's valuations of `sp_layer`'s names are the three layers' calls
(`SphincsEnd.spLayersAt_of_framesP`, `sp_layer` found at its position, `coreProgram_find?_at`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Functions
open Common.Parameters

@[expose] public section

/-- **The frame map's valuations are the layers' calls** wherever the check's statements hold under
a call relation that unfolds at it in the guest's program. -/
theorem spLayersAt_of_frames {rd : Reader} {C : CallRel} {V : FrameMap} {σ : Val} {rest : List Stmt}
    {next : Prop} {kret : List E → Prop} (hV : UnfoldsVP coreProgram rd C V)
    (hh : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) : SpLayersAt rd σ (spLayersOf σ V) :=
  spLayersAt_of_framesP (coreProgram_find?_at (j := idx% «sp_layer») rfl) hV hh

end
end LeanVM.Guest.Functions.Sig
