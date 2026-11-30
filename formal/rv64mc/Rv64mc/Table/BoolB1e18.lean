/-
  Rv64mc.Table.BoolB1e18

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 18, at a plain `env` with `alloc`'s
  `hnext`:

  * `cloneFormsB`, `cloneFormsW`: `<Vec<Form> as Clone>::clone` (168) with no abort, `CloneFormsFreshT.PostT` (the
    clones' terms' blocks fresh) under `Fits` of `FormSizeB.cloneFormsBudget` (read at entry: the result's block and
    each `Form`'s and monomial's clone), and its heap use that budget; given its two bounds' words in the static data.
    At a memory holding the Model's `Form`s the budget is their `vfCost` (`CloneFormsBudB.budget_eq`), below `2 ^ 30`
    for every vector `build_layout` clones (`BoolB1eFits.cloneFormsFits`, `cloneColFits`).
  * `extendTrustedB`, `extendTrustedW`: `Vec<BusBlock>::extend_trusted` (176) with no abort,
    `ExtendTrustedKeepT.PostKT` (the old `BusBlock`s' coordinates kept) under `Fits` of
    `ExtendTrustedBParts.etBudget` (read at entry: `reserve`'s `reserveBudget 48` and each source's clone) and the
    closure's captures `Placed`, and its heap use that budget; over `cloneFormsW` and `BoolB1a.reserveBusBlockW`. At
    `build_layout`'s calls, with its capacity bound (`BuildLayoutBudB.capB`), the budget is at most `rsvK k` and the
    table's `pushC` or `pullC` (`CloneFormsBudB.srcB_eq`), below `2 ^ 30` (`BoolB1eFits.extendTrustedFits`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Layout.CloneFormsB
import Rv64mc.Proof.Layout.ExtendTrustedB

namespace Rv64mc.Table.BoolB1e18

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdc : DataRef.InData env
    [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
      (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
include hnext hdc

/-- `<Vec<Form> as Clone>::clone` with no abort. -/
theorem cloneFormsB :
    CloneFormsB.SpecB env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone :=
  CloneFormsB.total env _ _ Alloc.Vec.VecForm.AsClone.Clone.link Alloc.Vec.VecForm.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecForm.AsClone.Clone.wf hdc (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext)
    (BoolB1a3.cloneUsizeW env hnext) (RuntimeT.handleError env)

/-- Its heap use: `NEXT` at most `cloneFormsBudget` higher. -/
theorem cloneFormsW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone
      (CloneFormsB.PreB env)
      (fun regs m r' m' => CloneFormsFreshT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FormSizeB.cloneFormsBudget regs m)
      Spec.Runtime.SretVecOut :=
  CloneFormsB.within (cloneFormsB env hnext hdc) fun hE => cloneFormsB (env.lowerHeap hE) hnext hdc

/-- `Vec<BusBlock>::extend_trusted` with no abort, the old `BusBlock`s' coordinates kept. -/
theorem extendTrustedB :
    ExtendTrustedB.SpecB env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77
      Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 :=
  ExtendTrustedB.total env _ _ Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.link
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.tmpl_eq
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.wf (by decide) (by decide)
    (BoolB1a.reserveBusBlockW env hnext) (cloneFormsW env hnext hdc)

/-- Its heap use: `NEXT` at most `etBudget` higher. -/
theorem extendTrustedW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77
      Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedKeepT.PostKT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m)
      ExtendTrustedT.OutT :=
  ExtendTrustedB.within (extendTrustedB env hnext hdc) fun hE => extendTrustedB (env.lowerHeap hE) hnext hdc

end

end Rv64mc.Table.BoolB1e18

/-- info: 'Rv64mc.Table.BoolB1e18.cloneFormsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.cloneFormsB

/-- info: 'Rv64mc.Table.BoolB1e18.cloneFormsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.cloneFormsW

/-- info: 'Rv64mc.Table.BoolB1e18.extendTrustedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.extendTrustedB

/-- info: 'Rv64mc.Table.BoolB1e18.extendTrustedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.extendTrustedW
