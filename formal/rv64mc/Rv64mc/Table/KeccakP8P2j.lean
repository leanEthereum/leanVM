/-
  Rv64mc.Table.KeccakP8P2j

  The Keccak GKR leaves of wave 8 track P2j at the image (`liftProg Gen.fns`), each a functional total contract at
  its index with the generated link, the stack `Gen.Needs` gives and its callees' theorems, and the windowed partial
  contract from it: `verify_layer`'s `claim.point.iter().map(Some)` builder (`FromIterOptW.FnT`, over
  `RuntimeT.alloc`, `AllocT.reserveOptionE`, `RuntimeT.handleError`) and its products builder (`FromIterEW.FnT`, over
  those, `AllocT.reserveE`, `FieldT.eMul` and `RuntimeT.panicBoundsCheck`), and its lane weights' `try_from_fn`
  (`TryFromFnW.FnT`, over `FieldT.eMul`, `RuntimeT.panicBoundsCheck` and `CopyUseT.memcpy`). Left as hypotheses:
  the builders' and `try_from_fn`'s words in the static data (`DataRef.InData`), `clmul_low`'s constant table
  (`FieldT.ClmulTable`) and the allocator's two facts, all environment facts.

  ## Main results

  * `pointSomeF`, `pointSomeW`, `nextWeightsF`, `nextWeightsW`, `laneWeightsF`, `laneWeightsW`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.FieldT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Keccak.TryFromFnW
import Rv64mc.Proof.Runtime.FromIterOptW
import Rv64mc.Proof.Runtime.FromIterEW

namespace Rv64mc.Table.KeccakP8P2j

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof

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

/-- `(0..1600).map(|i| lane_weights[i / 64] * eq_z[i % 64]).collect()` builds the products. -/
theorem nextWeightsF (hd : FieldT.ClmulTable env) :
    FromIterEW.FnT env (liftProg fns) Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter :=
  FromIterEW.total env _ _ Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.link
    Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.tmpl_eq
    Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)
    (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

/-- **`Spec.Keccak.NextWeights`' contract, windowed, under the safety precondition.** -/
theorem nextWeightsW (hd : FieldT.ClmulTable env) :
    FromIterEW.specW env (liftProg fns) Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter :=
  FromIterEW.ofT (nextWeightsF env hnext hend hd)

omit hnext hend in
/-- `std::array::from_fn` builds `verify_layer`'s 25 lane weights, `LaneWeights.laneWeights`. -/
theorem laneWeightsF (hd : FieldT.ClmulTable env)
    (hdat : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)]) :
    Keccak.TryFromFnW.FnT env (liftProg fns) Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d
      Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d :=
  Keccak.TryFromFnW.total env _ _ Core.Array.TryFromFnNeverShortCircuHc949fc7d.link
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf hdat
    (by decide) (by decide) (by decide) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env) (CopyUseT.memcpy env)

omit hnext hend in
/-- **`Spec.Keccak.LaneWeights`' contract, windowed, under the safety precondition.** -/
theorem laneWeightsW (hd : FieldT.ClmulTable env)
    (hdat : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)]) :
    Keccak.TryFromFnW.specW env (liftProg fns) Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d
      Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d :=
  Keccak.TryFromFnW.ofT (laneWeightsF env hd hdat)

end Rv64mc.Table.KeccakP8P2j

/-- info: 'Rv64mc.Table.KeccakP8P2j.pointSomeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.pointSomeF

/-- info: 'Rv64mc.Table.KeccakP8P2j.pointSomeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.pointSomeW

/-- info: 'Rv64mc.Table.KeccakP8P2j.nextWeightsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.nextWeightsF

/-- info: 'Rv64mc.Table.KeccakP8P2j.nextWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.nextWeightsW

/-- info: 'Rv64mc.Table.KeccakP8P2j.laneWeightsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.laneWeightsF

/-- info: 'Rv64mc.Table.KeccakP8P2j.laneWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2j.laneWeightsW
