/-
  Rv64mc.Table.MultilinearP8P0

  `Placement::eq_above`'s windowed partial contract at the image (`liftProg Gen.fns`), from its total theorem
  (`MultilinearT6e.eqAbove`) by `EqAboveW.ofT`. Left as hypotheses: the environment's facts `MultilinearT6e.eqAbove`
  takes (`clmul_low`'s constant table, `alloc`'s two about the image).

  ## Main results

  * `eqAboveW`
-/

import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Bridge.EqAboveW

namespace Rv64mc.Table.MultilinearP8P0

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bridge

/-- **`Placement::eq_above`'s windowed partial contract at the image** (function 101). -/
theorem eqAboveW (env : Env) (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    EqAboveW.specW env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove
      Needs.Verifier.Multilinear.Placement.EqAbove :=
  EqAboveW.ofT (MultilinearT6e.eqAbove env hd hnext hend)

end Rv64mc.Table.MultilinearP8P0

/-- info: 'Rv64mc.Table.MultilinearP8P0.eqAboveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P0.eqAboveW
