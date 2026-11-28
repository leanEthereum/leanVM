/-
  Rv64mc.Table.BoolB1e3

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 3, each over every `env` whose static data
  start at or above `HEAP_END` (`hlo`, true at the image, where they start at the heap's end), with no fact about the
  heap's end:

  * `stackedBlocksBFE`, `stackedBlocksBFEW`: `stacked_blocks` with no abort and its value (`StackedBlocksBF`), at a
    plain `env` through `Env.raise` (`Env.raise_lowerHeap`, `HoldsT.of_heapEnd_le`).
  * `stackB`, `stackW`: `stack` with no abort, budget `stBudget`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e2
import Rv64mc.Table.BoolB1a2
import Rv64mc.Proof.Layout.StackB
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.BoolB1e3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
include hnext hlo

/-- `stacked_blocks` with no abort and its value, at `env`. -/
theorem stackedBlocksBFE :
    StackedBlocksBF.SpecBF env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e2.stackedBlocksBF (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo)

theorem stackedBlocksBFEW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks
      (StackedBlocksB.PreB env) (fun regs m r' m' => StackedBlocksW.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StackedBlocksB.sbBudget regs m) Spec.Runtime.SretVecOut :=
  StackedBlocksBF.within (stackedBlocksBFE env hnext hlo) fun _ => BoolB1e2.stackedBlocksB _ hnext

theorem stackB : StackB.SpecB env (liftProg fns) Idx.Verifier.Layout.Stack Needs.Verifier.Layout.Stack :=
  StackB.total env _ _ Verifier.Layout.Stack.link Verifier.Layout.Stack.tmpl_eq Verifier.Layout.Stack.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (stackedBlocksBFEW env hnext hlo) (RuntimeT.handleError env) (BoolB1a.allocW env hnext)
    (BoolB1a.reserveUsizeW env hnext) (BoolB1e.stackOffsetsW env hnext) (BoolB1a2.tryAllocateInW env hnext)
    (RuntimeT.panicBoundsCheck env)

theorem stackW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Stack Needs.Verifier.Layout.Stack (StackB.PreB env)
      (fun regs m r' m' => StackT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StackB.stBudget regs m) (Spec.Whir.SretOut 32) :=
  StackB.within (stackB env hnext hlo) fun hE => stackB (env.lowerHeap hE) hnext hlo

end Rv64mc.Table.BoolB1e3

/-- info: 'Rv64mc.Table.BoolB1e3.stackedBlocksBFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e3.stackedBlocksBFE

/-- info: 'Rv64mc.Table.BoolB1e3.stackedBlocksBFEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e3.stackedBlocksBFEW

/-- info: 'Rv64mc.Table.BoolB1e3.stackB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e3.stackB

/-- info: 'Rv64mc.Table.BoolB1e3.stackW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e3.stackW
