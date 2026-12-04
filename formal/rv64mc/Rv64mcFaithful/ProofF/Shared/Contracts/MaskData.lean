/-
  Rv64mcFaithful.ProofF.Shared.Contracts.MaskData

  **The mask `0xaaaaaaaaaaaaaaaa` at `0xa00003e0` in the image's static data**, stated once. `RingWeight::evaluate`
  reads it, and closure 1's and `verify_stacked_opening`'s images take it from there. Track L's `build_layout` and
  its flushes take a hypothesis of this form inline; its body is exactly that membership, so the two are the same
  proposition. It is an environment fact: the final
  environment's composition discharges it once from the image's static data.

  ## Main definitions

  * `MaskAData`
-/

import Rv64mc.CoreH.Env

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64

/-- **The mask `0xaaaaaaaaaaaaaaaa` in the static data**, at its image address `0xa00003e0`. An environment
fact. -/
def MaskAData (env : EnvH) : Prop := (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data

end Rv64mc.ProofF.Shared
