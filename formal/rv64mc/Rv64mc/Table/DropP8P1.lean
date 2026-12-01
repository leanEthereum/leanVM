/-
  Rv64mc.Table.DropP8P1

  The drop glue of `Vec<Vec<Form>>`, `Vec<BusBlock>` and `Vec<Table>` at the image (`Proof/Runtime/DropVecs.lean`),
  and `Layout`'s with them: `Table/Runtime.dropLayout` with no hypothesis left.

  ## Main results

  * `dropVecVecForm`, `dropVecBusBlock`, `dropVecTable`, `dropLayout`
-/

import Rv64mc.Table.Runtime
import Rv64mc.Proof.Runtime.DropVecs

namespace Rv64mc.Table.DropP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime

variable (env : Env)

/-- **The drop glue of `Vec<Vec<Form>>` at the image** (function 69). -/
theorem dropVecVecForm :
    DropSpec env (liftProg fns) Idx.Core.Ptr.DropGlueVecVecForm Needs.Core.Ptr.DropGlueVecVecForm :=
  Proof.Runtime.DropVecs.vecVecForm_ok env _ _ Core.Ptr.DropGlueVecVecForm.link Core.Ptr.DropGlueVecVecForm.tmpl_eq
    Core.Ptr.DropGlueVecVecForm.wf (by decide) (Table.Runtime.dropVecForm env)

/-- **The drop glue of `Vec<BusBlock>` at the image** (function 72). -/
theorem dropVecBusBlock :
    DropSpec env (liftProg fns) Idx.Core.Ptr.DropGlueVecBusBlock Needs.Core.Ptr.DropGlueVecBusBlock :=
  Proof.Runtime.DropVecs.vecBusBlock_ok env _ _ Core.Ptr.DropGlueVecBusBlock.link Core.Ptr.DropGlueVecBusBlock.tmpl_eq
    Core.Ptr.DropGlueVecBusBlock.wf (by decide) (Table.Runtime.dropVecForm env)

/-- **The drop glue of `Vec<Table>` at the image** (function 71). -/
theorem dropVecTable : DropSpec env (liftProg fns) Idx.Core.Ptr.DropGlueVecTable Needs.Core.Ptr.DropGlueVecTable :=
  Proof.Runtime.DropVecs.vecTable_ok env _ _ Core.Ptr.DropGlueVecTable.link Core.Ptr.DropGlueVecTable.tmpl_eq
    Core.Ptr.DropGlueVecTable.wf (by decide) (dropVecVecForm env)

/-- **The drop glue of `Layout` at the image** (function 70), with no hypothesis. -/
theorem dropLayout : DropSpec env (liftProg fns) Idx.Core.Ptr.DropGlueLayout Needs.Core.Ptr.DropGlueLayout :=
  Table.Runtime.dropLayout env (dropVecTable env) (dropVecBusBlock env)

end Rv64mc.Table.DropP8P1

/-- info: 'Rv64mc.Table.DropP8P1.dropVecVecForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.DropP8P1.dropVecVecForm

/-- info: 'Rv64mc.Table.DropP8P1.dropVecBusBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.DropP8P1.dropVecBusBlock

/-- info: 'Rv64mc.Table.DropP8P1.dropVecTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.DropP8P1.dropVecTable

/-- info: 'Rv64mc.Table.DropP8P1.dropLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.DropP8P1.dropLayout
