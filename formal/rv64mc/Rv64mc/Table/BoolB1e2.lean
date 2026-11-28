/-
  Rv64mc.Table.BoolB1e2

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, item 2 (the layout's allocating functions), each
  over every `env` with environment facts that do not read the heap's end, with its `within` corollary:

  * `qkeccakSlotW`, `isOutputLaneW`: their total contracts' heap use (`NEXT` kept; neither has a stopping set).
  * `stackedBlocksB`, `stackedBlocksW`: `stacked_blocks` with no abort, budget `39 + n (24 n + 79)`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e
import Rv64mc.Table.LayoutLeafT
import Rv64mc.Proof.Layout.StackedBlocksB

namespace Rv64mc.Table.BoolB1e2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env)

theorem qkeccakSlotW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.QkeccakSlot Needs.Verifier.Layout.QkeccakSlot (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.QkeccakSlot.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (LayoutLeafT.qkeccakSlot env)
    (fun hE => LayoutLeafT.qkeccakSlot (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

theorem isOutputLaneW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.IsOutputLane Needs.Verifier.Layout.IsOutputLane (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.IsOutputLane.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (LayoutLeafT.isOutputLane env)
    (fun hE => LayoutLeafT.isOutputLane (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem stackedBlocksB :
    StackedBlocksB.SpecB env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks :=
  StackedBlocksB.total env _ _ Verifier.Layout.StackedBlocks.link Verifier.Layout.StackedBlocks.tmpl_eq
    Verifier.Layout.StackedBlocks.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (qkeccakSlotW env) (isOutputLaneW env) (BoolB1a.allocW env hnext) (BoolB1a.reserveUsizeW env hnext)
    (RuntimeT.handleError env)

theorem stackedBlocksW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks
      (StackedBlocksB.PreB env) (fun regs m r' m' => ColumnKappasT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StackedBlocksB.sbBudget regs m) Spec.Runtime.SretVecOut :=
  StackedBlocksB.within (stackedBlocksB env hnext) fun hE => stackedBlocksB (env.lowerHeap hE) hnext

end

end Rv64mc.Table.BoolB1e2

/-- info: 'Rv64mc.Table.BoolB1e2.qkeccakSlotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e2.qkeccakSlotW

/-- info: 'Rv64mc.Table.BoolB1e2.isOutputLaneW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e2.isOutputLaneW

/-- info: 'Rv64mc.Table.BoolB1e2.stackedBlocksB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e2.stackedBlocksB

/-- info: 'Rv64mc.Table.BoolB1e2.stackedBlocksW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e2.stackedBlocksW
