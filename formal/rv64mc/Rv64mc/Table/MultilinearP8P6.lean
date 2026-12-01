/-
  Rv64mc.Table.MultilinearP8P6

  `Placement::stack_point`'s functional total contract and windowed partial contract at the image
  (`liftProg Gen.fns`): the functional total theorem at its index with the generated link, the stack `Gen.Needs`
  gives and its callees' total theorems (`MultilinearT2.selectorPoint`, `RuntimeP8P3i.concatSliceF`), and the
  windowed partial contract from it by `ofT`. Left as hypotheses: the allocator's two facts.

  ## Main results

  * `stackPointF`, `stackPointW`
-/

import Rv64mc.Table.MultilinearT2
import Rv64mc.Table.RuntimeP8P3i
import Rv64mc.Proof.Multilinear.StackPointW

namespace Rv64mc.Table.MultilinearP8P6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Placement::stack_point` (function 131) returns `Model.PlacementRust.stackPoint`'s point. -/
theorem stackPointF :
    StackPointW.FnT env (liftProg fns) Idx.Verifier.Multilinear.Placement.StackPoint
      Needs.Verifier.Multilinear.Placement.StackPoint :=
  StackPointW.total env _ _ _ Verifier.Multilinear.Placement.StackPoint.tmpl_eq
    Verifier.Multilinear.Placement.StackPoint.wf (by decide) (by decide)
    (MultilinearT2.selectorPoint env hnext hend) (RuntimeP8P3i.concatSliceF env hnext hend)

/-- `stack_point`'s windowed partial contract. -/
theorem stackPointW :
    StackPointW.specW env (liftProg fns) Idx.Verifier.Multilinear.Placement.StackPoint
      Needs.Verifier.Multilinear.Placement.StackPoint :=
  StackPointW.ofT (stackPointF env hnext hend)

end Rv64mc.Table.MultilinearP8P6

/-- info: 'Rv64mc.Table.MultilinearP8P6.stackPointF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6.stackPointF

/-- info: 'Rv64mc.Table.MultilinearP8P6.stackPointW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6.stackPointW
