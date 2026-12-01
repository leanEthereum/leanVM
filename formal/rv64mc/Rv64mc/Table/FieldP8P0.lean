/-
  Rv64mc.Table.FieldP8P0

  `powers`'s windowed partial contract at the image (`liftProg Gen.fns`), from its total theorem (`FieldT2.powers`)
  by `PowersW.ofT`. Left as hypotheses: the environment's facts `FieldT2.powers` takes (`alloc`'s two about the image,
  `clmul_low`'s constant table).

  ## Main results

  * `powersW`
-/

import Rv64mc.Table.FieldT2
import Rv64mc.Proof.Bridge.PowersW

namespace Rv64mc.Table.FieldP8P0

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bridge

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`powers`'s windowed partial contract at the image** (function 53). -/
theorem powersW (hd : FieldT.ClmulTable env) :
    PowersW.specW env (liftProg fns) Idx.Verifier.Field.Powers Needs.Verifier.Field.Powers :=
  PowersW.ofT (FieldT2.powers env hnext hend hd)

end Rv64mc.Table.FieldP8P0

/-- info: 'Rv64mc.Table.FieldP8P0.powersW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P0.powersW
