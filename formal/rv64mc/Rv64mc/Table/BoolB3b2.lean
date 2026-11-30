/-
  Rv64mc.Table.BoolB3b2

  Wave 8 track B3b batch 2, `walk`'s `extend_desugared` at the image (`liftProg Gen.fns`):

  * `onStackL`, `onStackLW`: `ColumnClaim::on_stack` (130) with no abort and the point's length
    (`OnStackBL.specL`: budget `osBudgetL`, none on a `None` placement), over `BoolB1b3.stackPointB`.
  * `extendStackWeightsB`, `extendStackWeightsW`: `extend_desugared` (64) with no abort
    (`ExtendDesugaredB.specB`: at most one element per claim pushed, `StackClaimsOk stack_log` kept), budget
    `edBudget`, over `onStackLW`, `BoolB1a.memcpyN` and `BoolB1a.doReserveW`.
  * `edBudgetLt`: `edBudget` below `2^30` with at most `512` claims, at most one element at the entry and
    `stack_log ≤ 30`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.ExtendDesugaredB

namespace Rv64mc.Table.BoolB3b2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`ColumnClaim::on_stack` with no abort and the point's length** (function 130). -/
theorem onStackL :
    OnStackBL.specL env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack :=
  OnStackBL.totalL env _ _ _ Verifier.Bus.ColumnClaim.OnStack.tmpl_eq Verifier.Bus.ColumnClaim.OnStack.wf
    (by decide) (by decide) (BoolB1b3.stackPointB env hnext) (RuntimeT.panicBoundsCheck env)

theorem onStackLW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack
      (OnStackBL.PreL env)
      (fun regs m r' m' => OnStackBL.PostL env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + OnStackBL.osBudgetL regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) :=
  OnStackBL.withinL (onStackL env hnext) fun hE => onStackL (env.lowerHeap hE) hnext

/-- **`extend_desugared` with no abort** (function 64). -/
theorem extendStackWeightsB :
    ExtendDesugaredB.specB env (liftProg fns) Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  ExtendDesugaredB.totalB env _ _ _ Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf (by decide) (by decide) (by decide)
    (onStackLW env hnext) (BoolB1a.memcpyN env) (BoolB1a.doReserveW env hnext)

theorem extendStackWeightsW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (ExtendDesugaredB.PreB env)
      (fun regs m r' m' => ExtendDesugaredB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendDesugaredB.edBudget regs m) ExtendDesugaredT.Out :=
  ExtendDesugaredB.within (extendStackWeightsB env hnext) fun hE => extendStackWeightsB (env.lowerHeap hE) hnext

omit hnext in
/-- **`extend_desugared`'s budget below `2^30`** at the image's shape. -/
theorem edBudgetLt {regs : Reg → Word} {m : MachineState} (hK : ExtendDesugaredB.nClaims regs m ≤ 512)
    (hL : (vecLen m (regs .x10)).toNat ≤ 1) (hn : ExtendDesugaredB.stackLog regs m ≤ 30) :
    ExtendDesugaredB.edBudget regs m < 2 ^ 30 :=
  ExtendDesugaredB.edBudget_lt hK hL hn

end Rv64mc.Table.BoolB3b2

/-- info: 'Rv64mc.Table.BoolB3b2.onStackL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b2.onStackL

/-- info: 'Rv64mc.Table.BoolB3b2.onStackLW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b2.onStackLW

/-- info: 'Rv64mc.Table.BoolB3b2.extendStackWeightsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b2.extendStackWeightsB

/-- info: 'Rv64mc.Table.BoolB3b2.extendStackWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b2.extendStackWeightsW

/-- info: 'Rv64mc.Table.BoolB3b2.edBudgetLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b2.edBudgetLt
