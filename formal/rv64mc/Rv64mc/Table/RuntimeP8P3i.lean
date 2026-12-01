/-
  Rv64mc.Table.RuntimeP8P3i

  `Vec<E>::spec_extend` from a slice and `<[&[E]] as Concat<E>>::concat`, functional total contracts and windowed
  partial contracts at the image (`liftProg Gen.fns`): each function's functional total theorem at its index with the
  generated link, the stack `Gen.Needs` gives and its callees' total theorems, and `concat`'s windowed partial
  contract from it by `ofT`. Left as hypotheses: the allocator's two facts.

  ## Main results

  * `specExtendF`, `concatSliceF`, `concatSliceW`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.ConcatSliceEW

namespace Rv64mc.Table.RuntimeP8P3i

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Vec<E>::spec_extend` from a slice (function 106) appends the slice's elements. -/
theorem specExtendF :
    SpecExtendW.FnT env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend :=
  SpecExtendW.total env _ _ Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.link
    Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.wf (by decide) (by decide)
    (AllocT.reserveE env hnext hend) (CopyUseT.memcpy env)

/-- `<[&[E]] as Concat<E>>::concat` (function 87) concatenates its slices. -/
theorem concatSliceF :
    ConcatSliceEW.FnT env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat :=
  ConcatSliceEW.total env _ _ Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.link
    Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.tmpl_eq Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.wf (by decide)
    (by decide) (by decide) (RuntimeT.alloc env hnext hend) (specExtendF env hnext hend) (RuntimeT.handleError env)

/-- `concat`'s windowed partial contract. -/
theorem concatSliceW :
    ConcatSliceEW.specW env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat :=
  ConcatSliceEW.ofT (concatSliceF env hnext hend)

end Rv64mc.Table.RuntimeP8P3i

/-- info: 'Rv64mc.Table.RuntimeP8P3i.specExtendF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3i.specExtendF

/-- info: 'Rv64mc.Table.RuntimeP8P3i.concatSliceF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3i.concatSliceF

/-- info: 'Rv64mc.Table.RuntimeP8P3i.concatSliceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3i.concatSliceW
