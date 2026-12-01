/-
  Rv64mc.Table.HashP8P1

  `Digest::words` and `Digest::halves` at the image with `compiler_builtins`' `memcpy` proved
  (`Table/RuntimeP8P1.builtinMemcpy`): `Table/Hash.lean`'s theorems with no hypothesis left.

  ## Main results

  * `digestWords`, `digestHalves`
-/

import Rv64mc.Table.Hash
import Rv64mc.Table.RuntimeP8P1

namespace Rv64mc.Table.HashP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`Digest::words` at the image** (function 144), with `memcpy` proved. -/
theorem digestWords :
    Spec.Hash.DigestWords.spec env (liftProg fns) Idx.Verifier.Hash.Digest.Words Needs.Verifier.Hash.Digest.Words :=
  Table.Hash.digestWords env (RuntimeP8P1.builtinMemcpy env)

/-- **`Digest::halves` at the image** (function 56), with `memcpy` proved. -/
theorem digestHalves :
    Spec.Hash.DigestHalves.spec env (liftProg fns) Idx.Verifier.Hash.Digest.Halves Needs.Verifier.Hash.Digest.Halves :=
  Table.Hash.digestHalves env (RuntimeP8P1.builtinMemcpy env)

end Rv64mc.Table.HashP8P1

/-- info: 'Rv64mc.Table.HashP8P1.digestWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P1.digestWords

/-- info: 'Rv64mc.Table.HashP8P1.digestHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P1.digestHalves
