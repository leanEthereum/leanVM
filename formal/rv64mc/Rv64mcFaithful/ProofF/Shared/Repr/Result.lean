/-
  Rv64mcFaithful.ProofF.Shared.Repr.Result

  **`Result<E, VerifierError>` in the faithful image's memory** (`GenF.Layouts.ResultE`: tagged, 24 bytes), for a
  Model function returning `Option E`: `some v` is the `Ok` tag with `v`'s limbs, `none` the `Err` tag.

  The `Err` arm pins the tag only, not the `VerifierError` payload at `Err.f0`: a Model in `Option` does not say
  which error the Rust returns. A caller that branches on the error's variant needs a richer predicate over a Model
  that names it.

  ## Main definitions

  * `ResultEAtH`
-/

import Rv64mc.Model.Field
import Rv64mc.GenF.Layouts
import Rv64mc.Core.Repr

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- **A `Result<E, VerifierError>` at `a`** (`GenF.Layouts.ResultE`) for the Model's `Option E`: `Ok` (tag `0`) with
the value's limbs, or the `Err` tag `1` (its payload unconstrained). -/
def ResultEAtH (m : MachineState) (a : Word) : Option E → Prop
  | some v => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.tag ∧
      m.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0) = (Model.limbs v).1 ∧
      m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8)) = (Model.limbs v).2
  | none => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Err.tag

end Rv64mc.ProofF.Shared
