/-
  Rv64mc.Table.FlushesT7a

  The `Flushes` builders' second contracts at the image (`liftProg Gen.fns`), each stating where its result lies
  (`PairFootT.Grows`, what `tables` needs to copy every `Flushes` into its `Vec<Table>`'s buffer): `Flushes::pair`
  (`PairFootT`, from `FlushesT6e.pairForm`). Left as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`).

  ## Main results

  * `pairFoot`
-/

import Rv64mc.Table.FlushesT6g
import Rv64mc.Proof.Layout.PairFootT

namespace Rv64mc.Table.FlushesT7a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Flushes::pair` at the image** (function 200), growing a `Flushes` of `Form`s by its two pushed vectors. -/
theorem pairFoot :
    PairFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairFootT.SpecF.of_pairFormT (FlushesT6e.pairForm env hnext hend)

end Rv64mc.Table.FlushesT7a

/-- info: 'Rv64mc.Table.FlushesT7a.pairFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.pairFoot
