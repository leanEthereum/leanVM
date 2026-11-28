/-
  Rv64mc.Table.KeccakP8P2j

  The Keccak GKR leaves of wave 8 track P2j at the image (`liftProg Gen.fns`), each a functional total contract at
  its index with the generated link, the stack `Gen.Needs` gives and its callees' theorems, and the windowed partial
  contract from it: `verify_layer`'s `claim.point.iter().map(Some)` builder (`FromIterOptW.FnT`, over
  `RuntimeT.alloc`, `AllocT.reserveOptionE`, `RuntimeT.handleError`). Left as hypotheses: the builder's bound in the
  static data (`DataRef.InData`) and the allocator's two facts, all environment facts.

  ## Main results

  * `pointSomeF`, `pointSomeW`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Proof.Runtime.FromIterOptW

namespace Rv64mc.Table.KeccakP8P2j

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `claim.point.iter().map(Some).collect()` builds `Model`'s `claim.point.map some`. -/
theorem pointSomeF
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    FromIterOptW.FnT env (liftProg fns)
      Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter :=
  FromIterOptW.total env _ _ Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.tmpl_eq
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.wf hd
    (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveOptionE env hnext hend) (RuntimeT.handleError env)

/-- **`Spec.Keccak.PointSome`'s contract, windowed, under the safety precondition.** -/
theorem pointSomeW
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    FromIterOptW.specW env (liftProg fns)
      Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter :=
  FromIterOptW.ofT (pointSomeF env hnext hend hd)

end Rv64mc.Table.KeccakP8P2j

/-- info: 'Rv64mc.Table.KeccakP8P2j.pointSomeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.pointSomeF

/-- info: 'Rv64mc.Table.KeccakP8P2j.pointSomeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.pointSomeW
