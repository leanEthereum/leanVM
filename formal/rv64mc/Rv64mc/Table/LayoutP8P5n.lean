/-
  Rv64mc.Table.LayoutP8P5n

  `stack` (function 182) at the image (`liftProg Gen.fns`), functionally: its total theorem whose postcondition is
  `Model.stackRust kappas` (`StackF`), at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' theorems (`stacked_blocks` and `stack_offsets` functional, `try_allocate_in` with its zeroed bytes), and
  the windowed partial contract from it by `ofF`. Left as hypotheses: the allocator's two facts (`NEXT`'s data
  reference and the heap's end), environment facts.

  ## Main results

  * `stackF`, `stackW`
-/

import Rv64mc.Table.LayoutP8P5b
import Rv64mc.Table.MultilinearP8P6d
import Rv64mc.Table.VecT
import Rv64mc.Proof.Layout.StackF

namespace Rv64mc.Table.LayoutP8P5n

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `stack` (function 182) returns `Model.stackRust kappas`, total. -/
theorem stackF : StackF.SpecF env (liftProg fns) Idx.Verifier.Layout.Stack Needs.Verifier.Layout.Stack :=
  StackF.total env _ _ Verifier.Layout.Stack.link Verifier.Layout.Stack.tmpl_eq Verifier.Layout.Stack.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Table.LayoutP8P5b.stackedBlocksF env hnext hend) (Table.RuntimeT.handleError env)
    (Table.RuntimeT.alloc env hnext hend) (Table.AllocT.reserveUsize env hnext hend)
    (Table.MultilinearP8P6d.stackOffsetsF env hnext hend) (Table.VecT.tryAllocateIn env hnext hend)
    (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem stackW : StackF.specW env (liftProg fns) Idx.Verifier.Layout.Stack Needs.Verifier.Layout.Stack :=
  StackF.ofF (stackF env hnext hend)

end Rv64mc.Table.LayoutP8P5n

/-- info: 'Rv64mc.Table.LayoutP8P5n.stackF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5n.stackF

/-- info: 'Rv64mc.Table.LayoutP8P5n.stackW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5n.stackW
