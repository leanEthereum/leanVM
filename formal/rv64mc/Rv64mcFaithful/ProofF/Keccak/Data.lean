/-
  Rv64mcFaithful.ProofF.Keccak.Data

  **A word of the image's static data that track K's proofs read**, stated once (review of K1, R1-4): the multiplier
  `0x3333333333333334` (`⌈2^64 / 5⌉`) at `0xa0000338`, by which rustc divides by 5 (`try_from_fn`'s lanes,
  `linear_transpose`'s columns). An environment fact, which the image's static data discharge.

  ## Main definitions

  * `DivFiveData`
-/

import Rv64mc.CoreH.Env

namespace Rv64mc.ProofF.Keccak

open RiscvZkvm.Rv64

/-- **The divide-by-5 multiplier in the static data**, at its image address. -/
def DivFiveData (env : EnvH) : Prop := (0xa0000338#64, 0x3333333333333334#64) ∈ env.data

end Rv64mc.ProofF.Keccak
