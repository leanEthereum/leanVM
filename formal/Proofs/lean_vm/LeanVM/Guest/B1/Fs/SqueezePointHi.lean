/-
  LeanVM.Guest.B1.Fs.SqueezePointHi

  B1 for `squeeze_point_from`: the deployed functions of more rounds, a sibling of `SqueezePointLo` built beside it.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePointBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Core.Vc
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

set_option maxHeartbeats 400000 in
/-- `squeeze_point_from__L{k}`'s core IR is its meaning (`spf_iff`). -/
per_index spf_holds (k : 24, 6 + spfDeployed.length) : ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd (spfName k) args rets ↔ MeaningSqueezePointFrom k rd args rets := by
  intro rd args rets
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := spfName k) (j := idx% «squeeze_point_from__L{k}»)
    (f := Fn.«squeeze_point_from__L{k}».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_even] <;>
    first | exact spf_iff k (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

end
end LeanVM.Guest.B1
