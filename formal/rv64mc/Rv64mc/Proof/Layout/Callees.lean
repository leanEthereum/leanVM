/-
  Rv64mc.Proof.Layout.Callees

  **The callee contracts the layout proofs take as hypotheses**, re-exported under `Layout.Hyp.…`: `ClmulC`,
  `EPowC`, `EPowPost` (`Shared/Contracts/Field.lean`) and `MemmoveGH`, `MemcmpH` (`Shared/Contracts/Mem.lean`).
  `MemcpyGH` is reached through `BytecodeNew/Cut.lean`'s export.
-/

import Rv64mc.Proof.Shared.Contracts.Field
import Rv64mc.Proof.Shared.Contracts.Mem
import Rv64mc.Proof.BytecodeNew.Cut

namespace Rv64mc.Proof.Layout.Hyp

export Rv64mc.Proof.Shared.Contracts (ClmulC EPowC EPowPost)
export Rv64mc.Proof.Shared (MemmoveGH MemcmpH)

end Rv64mc.Proof.Layout.Hyp
