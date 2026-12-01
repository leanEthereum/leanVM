/-
  Rv64mc.Table.MultilinearP8P6f

  `dot`'s third total contract at the image (`DotLenT`: `Dot.Post` with the slices' lengths equal on return), over
  the same callees as `DotT2.dotOwn`. Left as a hypothesis: `clmul_low`'s constant in the image's static data
  (`FieldT.ClmulTable`), an environment fact.

  ## Main results

  * `dotLen`
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Multilinear.DotLenT
import Rv64mc.Gen.Link.Verifier.Multilinear

namespace Rv64mc.Table.MultilinearP8P6f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hd : FieldT.ClmulTable env)
include hd

/-- **`dot` at the image**, equal lengths on return. -/
theorem dotLen : DotLenT.specT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot :=
  DotLenT.total env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.assertFailedUsizeUsize env)

end Rv64mc.Table.MultilinearP8P6f

/-- info: 'Rv64mc.Table.MultilinearP8P6f.dotLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6f.dotLen
