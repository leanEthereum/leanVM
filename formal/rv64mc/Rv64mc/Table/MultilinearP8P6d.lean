/-
  Rv64mc.Table.MultilinearP8P6d

  `stack_offsets` (function 174) at the image (`liftProg Gen.fns`): its functional total theorem at its index with
  the generated link, the stack `Gen.Needs` gives and its callees' total theorems (`try_allocate_in` with its zeroed
  bytes, `Table/VecT.tryAllocateIn`), and the windowed partial contract from it by `ofT`. Left as hypotheses: the
  allocator's two facts (`NEXT`'s data reference and the heap's end), environment facts.

  ## Main results

  * `stackOffsetsF`, `stackOffsetsW`
-/

import Rv64mc.Table.VecT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Multilinear.StackOffsetsW
import Rv64mc.Gen.Link.Verifier.Multilinear

namespace Rv64mc.Table.MultilinearP8P6d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `stack_offsets` (function 174) returns `Model.stackOffsetsRust`, total. -/
theorem stackOffsetsF :
    StackOffsetsW.SpecF env (liftProg fns) Idx.Verifier.Multilinear.StackOffsets
      Needs.Verifier.Multilinear.StackOffsets :=
  StackOffsetsW.total env _ _ Verifier.Multilinear.StackOffsets.link Verifier.Multilinear.StackOffsets.tmpl_eq
    Verifier.Multilinear.StackOffsets.wf (by decide) (by decide) (by decide)
    (Table.VecT.tryAllocateIn env hnext hend) (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

/-- Its windowed partial contract. -/
theorem stackOffsetsW :
    StackOffsetsW.specW env (liftProg fns) Idx.Verifier.Multilinear.StackOffsets
      Needs.Verifier.Multilinear.StackOffsets :=
  StackOffsetsW.ofT (stackOffsetsF env hnext hend)

end Rv64mc.Table.MultilinearP8P6d

/-- info: 'Rv64mc.Table.MultilinearP8P6d.stackOffsetsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6d.stackOffsetsF

/-- info: 'Rv64mc.Table.MultilinearP8P6d.stackOffsetsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6d.stackOffsetsW
