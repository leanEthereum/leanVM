/-
  Rv64mc.Table.RuntimeP8P3j

  `<Option<E> as SpecFromElem>::from_elem` (`vec![elem; n]`) and `<[Vec<E>] as Concat<E>>::concat`, their functional
  total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each functional total theorem at
  its index with the generated link, the stack `Gen.Needs` gives and its callees' total theorems, and the windowed
  partial contract from it by `ofT`. Left as hypotheses: the allocator's two facts and, for `from_elem`, the bound's
  static data word (`DataRef.InData`), as in `VecT2`.

  ## Main results

  * `fromElemOptionEF`, `fromElemOptionEW`, `concatVecF`, `concatVecW`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.FromElemOptW
import Rv64mc.Proof.Runtime.ConcatVecEW
import Rv64mc.Table.RuntimeP8P3i

namespace Rv64mc.Table.RuntimeP8P3j

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

section
variable (hd : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hd

/-- `from_elem::<Option<E>>` (function 84) fills its vector with `n` copies of the element. -/
theorem fromElemOptionEF :
    FromElemOptW.FnT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal :=
  FromElemOptW.total env _ _ Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.wf hd (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveOptionE env hnext hend) (RuntimeT.handleError env)

/-- `from_elem::<Option<E>>`'s windowed partial contract. -/
theorem fromElemOptionEW :
    FromElemOptW.specW env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal :=
  FromElemOptW.ofT (fromElemOptionEF env hnext hend hd)

end

/-- `<[Vec<E>] as Concat<E>>::concat` (function 110) concatenates its two vectors. -/
theorem concatVecF :
    ConcatVecEW.FnT env (liftProg fns) Idx.Alloc.Slice.SliceVecE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat :=
  ConcatVecEW.total env _ _ Alloc.Slice.SliceVecE.AsConcatE.Concat.link
    Alloc.Slice.SliceVecE.AsConcatE.Concat.tmpl_eq Alloc.Slice.SliceVecE.AsConcatE.Concat.wf (by decide)
    (by decide) (by decide) (RuntimeT.alloc env hnext hend) (RuntimeP8P3i.specExtendF env hnext hend)
    (RuntimeT.handleError env)

/-- `concat`'s windowed partial contract. -/
theorem concatVecW :
    ConcatVecEW.specW env (liftProg fns) Idx.Alloc.Slice.SliceVecE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat :=
  ConcatVecEW.ofT (concatVecF env hnext hend)

end Rv64mc.Table.RuntimeP8P3j

/-- info: 'Rv64mc.Table.RuntimeP8P3j.fromElemOptionEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3j.fromElemOptionEF

/-- info: 'Rv64mc.Table.RuntimeP8P3j.fromElemOptionEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3j.fromElemOptionEW

/-- info: 'Rv64mc.Table.RuntimeP8P3j.concatVecF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3j.concatVecF

/-- info: 'Rv64mc.Table.RuntimeP8P3j.concatVecW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3j.concatVecW
