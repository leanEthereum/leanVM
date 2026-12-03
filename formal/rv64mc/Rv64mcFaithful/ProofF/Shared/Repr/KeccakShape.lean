/-
  Rv64mcFaithful.ProofF.Shared.Repr.KeccakShape

  **A `KeccakShape` in memory**: its two `usize` fields at `GenF.Layouts.KeccakShape`'s offsets, read as the Model's
  `KeccakShape`.

  Moved from `Keccak/Segments.lean`, so that `Shared/` imports no track module; the name keeps its namespace,
  `Rv64mc.ProofF.Keccak.Segments`.

  ## Main definitions

  * `shapeAt`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Model.KeccakGkr
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Keccak.Segments

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- The `KeccakShape` at `a`: its two `usize` fields. -/
def shapeAt (m : MachineState) (a : Word) : Model.KeccakShape :=
  ⟨(m.getMem (a + BitVec.ofNat 64 GenF.Layouts.KeccakShape.log_steps)).toNat,
    (m.getMem (a + BitVec.ofNat 64 GenF.Layouts.KeccakShape.depth)).toNat⟩

end Rv64mc.ProofF.Keccak.Segments
