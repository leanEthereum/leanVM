/-
  Rv64mcFaithful.ProofF.Layout.Callees

  **The frozen contracts of other tracks that wave L1's proofs take as hypotheses**, now imported from their owners'
  merged modules (`waves.md` 2.3): `ClmulC`, `EPowC`, `EPowPost` (track F, `Shared/Contracts/Field.lean`) and
  `MemmoveGH`, `MemcmpH` (track T, `Shared/Contracts/Mem.lean`). Until wave L1 they were verbatim copies here; the
  names `Layout.Hyp.…` stay, as aliases (`export`), so that L1's proofs name them unchanged. `MemcpyGH` is track T's
  too, reached through `BytecodeNew/Cut.lean`'s export.
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Layout.Hyp

export Rv64mc.ProofF.Shared.Contracts (ClmulC EPowC EPowPost)
export Rv64mc.ProofF.Shared (MemmoveGH MemcmpH)

end Rv64mc.ProofF.Layout.Hyp
