/-
  Rv64mc.Table.RuntimeP8P6e

  `Vec<Option<E>>`'s `from_iter` over `Some` (141) at the image (`liftProg Gen.fns`) with the empty result placed:
  `FromIterOptE.FnT` (`FromIterOptW.FnT`'s contract and, on an empty source, the result's pointer below `NEXT`),
  over the same callees as `KeccakP8P2j.pointSomeF`. Left as hypotheses: environment facts only (the allocator's two
  and the function's static word).

  ## Main results

  * `pointSomeE`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.KeccakP8P2j
import Rv64mc.Proof.Runtime.FromIterOptE

namespace Rv64mc.Table.RuntimeP8P6e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `claim.point.iter().map(Some).collect()` builds `claim.point.map some`, an empty result's pointer below `NEXT`. -/
theorem pointSomeE
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    FromIterOptE.FnT env (liftProg fns)
      Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter :=
  FromIterOptE.total env _ _ Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.tmpl_eq
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.wf hd
    (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveOptionE env hnext hend) (RuntimeT.handleError env)

end Rv64mc.Table.RuntimeP8P6e

/-- info: 'Rv64mc.Table.RuntimeP8P6e.pointSomeE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P6e.pointSomeE
