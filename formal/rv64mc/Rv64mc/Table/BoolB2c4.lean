/-
  Rv64mc.Table.BoolB2c4

  `MainSpecB`'s second contracts of wave 8's track B2c, batch 4, at the image (`liftProg Gen.fns`), each over every
  `env` with environment facts that do not read the heap's end:

  * `constraintsBL`, `constraintsWL`: `Table::constraints` (145) with no abort and its result of
    `N_CONSTRAINTS[opcode]` elements and an empty result's pointer `8` (`ConstraintsBL.SpecBL`), budget `39`; what
    `table_sumcheck`'s `dot` of the constraint powers' range with the constraints needs.
  * `tableSumcheckB`, `tableSumcheckW`: `table_sumcheck` (54) with no abort (`TableSumcheckB.specB`), budget
    `tsBudget`, below `2^30` at the image's shape (`TableSumcheckB.ts_lt`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e
import Rv64mc.Table.BoolB0
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.BoolB1b
import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.BoolB2c2F
import Rv64mc.Proof.Layout.ConstraintsBL
import Rv64mc.Proof.Bus.TableSumcheckB
import Rv64mc.Gen.Link.Verifier.Bus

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
      (ConstraintsB.PreB env) (fun regs m r' m' => (ConstraintsOwnT.PostT env regs m r' m' ∧
        ConstraintsBL.LenNc regs m') ∧ (env.next m').toNat ≤ (env.next m).toNat + JumpConstraintsB.jcBudget regs m)
      Spec.Runtime.SretVecOut :=
  ConstraintsBL.withinL (constraintsBL env hnext hd) fun hE => constraintsBL (env.lowerHeap hE) hnext hd

/-- **`table_sumcheck` with no abort** (function 54). -/
theorem tableSumcheckB (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Proof.Bus.TableSumcheckB.specB env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Proof.Bus.TableSumcheckB.totalB env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1a3.fromElemOptionEW env hnext hopt) (BoolB1c4.sumcheckW env hk hnext hd) (BoolB1a.allocW env hnext)
    (BoolB1a.reserveEW env hnext) (BoolB1a3.fromElemEW env hnext) (BoolB1c4.eMulW env hd) (BoolB0.memcpyW env)
    (BoolB2b2.nextScalarsWE env hk hnext) (BoolB1e.nConstraintsW env hnc) (constraintsWL env hnext hd)
    (BoolB1b.dotSafeW env hd) (BoolB2c2F.formEvaluateGW env hd)

/-- **Its heap use**: `NEXT` at most `tsBudget` bytes higher. -/
theorem tableSumcheckW (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck
      (Proof.Bus.TableSumcheckB.PreB env) (fun regs m r' m' => Proof.Bus.TableSumcheckB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Bus.TableSumcheckB.tsBudget regs m)
      Proof.Bus.TableSumcheckT.Out :=
  Proof.Bus.TableSumcheckB.within (tableSumcheckB env hnext hd hk hopt hnc hw)
    fun hE => tableSumcheckB (env.lowerHeap hE) hnext hd hk hopt hnc hw

end Rv64mc.Table.BoolB2c4

/-- info: 'Rv64mc.Table.BoolB2c4.constraintsBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.constraintsBL

/-- info: 'Rv64mc.Table.BoolB2c4.constraintsWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.constraintsWL

/-- info: 'Rv64mc.Table.BoolB2c4.tableSumcheckB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.tableSumcheckB

/-- info: 'Rv64mc.Table.BoolB2c4.tableSumcheckW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c4.tableSumcheckW
