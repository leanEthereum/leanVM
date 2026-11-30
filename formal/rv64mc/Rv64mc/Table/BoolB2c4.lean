/-
  Rv64mc.Table.BoolB2c4

  `MainSpecB`'s second contracts of wave 8's track B2c, batch 4, at the image (`liftProg Gen.fns`), each over every
  `env` with environment facts that do not read the heap's end:

  * `constraintsBL`, `constraintsWL`: `Table::constraints` (145) with no abort and its result of
    `N_CONSTRAINTS[opcode]` elements (`ConstraintsBL.SpecBL`), budget `39`; what `table_sumcheck`'s `dot` of the
    constraint powers' range with the constraints needs.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e
import Rv64mc.Proof.Layout.ConstraintsBL

namespace Rv64mc.Table.BoolB2c4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env)
include hnext hd

/-- **`Table::constraints` with no abort and its length** (function 145). -/
theorem constraintsBL :
    ConstraintsBL.SpecBL env (liftProg fns) Idx.Verifier.Layout.Table.Constraints
      Needs.Verifier.Layout.Table.Constraints :=
  ConstraintsBL.totalL env _ _ Verifier.Layout.Table.Constraints.link Verifier.Layout.Table.Constraints.tmpl_eq
    Verifier.Layout.Table.Constraints.wf ((BoolB1e.jumpConstraintsB env hnext hd).mono_need (by decide))

/-- **Its heap use**: `NEXT` at most `39` bytes higher. -/
theorem constraintsWL :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Table.Constraints Needs.Verifier.Layout.Table.Constraints
      (ConstraintsB.PreB env) (fun regs m r' m' => (ConstraintsT.PostT env regs m r' m' ∧
        ConstraintsBL.LenNc regs m') ∧ (env.next m').toNat ≤ (env.next m).toNat + JumpConstraintsB.jcBudget regs m)
      Spec.Runtime.SretVecOut :=
  ConstraintsBL.withinL (constraintsBL env hnext hd) fun hE => constraintsBL (env.lowerHeap hE) hnext hd

end Rv64mc.Table.BoolB2c4

/-- info: 'Rv64mc.Table.BoolB2c4.constraintsBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.constraintsBL

/-- info: 'Rv64mc.Table.BoolB2c4.constraintsWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.constraintsWL
