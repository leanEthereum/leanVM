/-
  Rv64mc.Table.BoolB1b3

  Wave 8's track B1b, second batch, at the image (`liftProg Gen.fns`), each over environment facts that do not read
  the heap's end, with its heap use (`HoldsT.within`, `...W`):

  * `powersB`: `powers` with no abort under `Fits` of `powBudget` (`PowersB.specB`), over `NEXT`'s data reference
    (`hnext`), the clmul table (`hd`) and `BoolB1a.allocW`.
  * `concatVecEB`: `<[Vec<E>] as Concat<E>>::concat` over two vectors with no abort under `Fits` of `cvBudget`
    (`ConcatVecEB.SpecB`), over `hnext`, `BoolB1a.allocW` and `BoolB1a4.specExtendEW`.
  * `concatSliceEB`: `<[&[E]] as Concat<E>>::concat` with no abort under `Fits` of `csBudget`
    (`ConcatSliceEB.SpecB`), over the same.
  * `stackPointB`: `Placement::stack_point` with no abort under `Fits` of `stBudget` (`StackPointB.specB`), over
    `hnext`, `BoolB1bI.selectorPointW` and `concatSliceEW`.
  * `eSumRangeB`: `verify_layer`'s projected term (`E::sum` 32) with no abort under `ESumRangeB.Room`
    (`ESumRangeB.SumSafeB`), over the clmul table, `RMFE_PROJECT` (`ht`) and `BoolB1b.eSumProjectB`; with no
    `hnext`. It keeps `NEXT` (`eSumRangeW`).
  * `eSumLaneB`: `verify_layer`'s bit-position sum (`E::sum` 27) with no abort under `ESumLaneB.LaneOk`
    (`ESumLaneB.SumSafeB`), over the clmul table and `BoolB1b.dotB`; it keeps `NEXT` (`eSumLaneW`).
  * `shuntEvalB`: the `multilinear_eval` collect's `GenericShunt::next` with no abort under `Fits` of `shBudget`
    (`ShuntEvalB.specB`), over `hnext`, the clmul table, `Scaled::new`'s divisor and `BoolB1bI.multilinearEvalEB`.

  ## Main results

  * `powersB`, `powersW`, `concatVecEB`, `concatVecEW`, `concatSliceEB`, `concatSliceEW`,
    `stackPointB`, `stackPointW`, `eSumRangeB`, `eSumRangeW`,
    `eSumLaneB`, `eSumLaneW`, `shuntEvalB`, `shuntEvalW`
-/

import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.BoolB1bI
import Rv64mc.Proof.Field.PowersB
import Rv64mc.Proof.Runtime.ConcatVecEB
import Rv64mc.Proof.Runtime.ConcatSliceEB
import Rv64mc.Proof.Multilinear.StackPointB
import Rv64mc.Proof.Field.ESumRangeB
import Rv64mc.Proof.Field.ESumLaneB
import Rv64mc.Proof.Multilinear.ShuntEvalB

namespace Rv64mc.Table.BoolB1b3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open RiscvZkvm.Rv64

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`powers` with no abort** (function 53). -/
theorem powersB (hd : FieldT.ClmulTable env) :
    PowersB.specB env (liftProg fns) Idx.Verifier.Field.Powers Needs.Verifier.Field.Powers :=
  PowersB.total env _ _ Verifier.Field.Powers.link Verifier.Field.Powers.tmpl_eq Verifier.Field.Powers.wf
    (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext) (FieldT.eMul env hd) (RuntimeT.handleError env)

theorem powersW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Powers Needs.Verifier.Field.Powers (PowersB.PreB env)
      (fun regs m r' m' => PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PowersB.PreB) (B := PowersB.powBudget) (powersB env hnext hd)
    (fun hE => powersB (env.lowerHeap hE) hnext hd) fun _ _ _ _ _ h hE => PowersB.preB_lower h hE

/-- **`<[Vec<E>] as Concat<E>>::concat` with no abort** (function 110). -/
theorem concatVecEB :
    ConcatVecEB.SpecB env (liftProg fns) Idx.Alloc.Slice.SliceVecE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat :=
  ConcatVecEB.total env _ _ Alloc.Slice.SliceVecE.AsConcatE.Concat.link
    Alloc.Slice.SliceVecE.AsConcatE.Concat.tmpl_eq Alloc.Slice.SliceVecE.AsConcatE.Concat.wf (by decide) (by decide)
    (by decide) (BoolB1a.allocW env hnext) (BoolB1a4.specExtendEW env hnext) (RuntimeT.handleError env)

theorem concatVecEW :
    HoldsT env (liftProg fns) Idx.Alloc.Slice.SliceVecE.AsConcatE.Concat Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat
      (ConcatVecEB.PreB env)
      (fun regs m r' m' => ConcatVecET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ConcatVecEB.cvBudget regs m)
      Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := ConcatVecEB.PreB) (B := ConcatVecEB.cvBudget) (concatVecEB env hnext)
    (fun hE => concatVecEB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => ConcatVecEB.preB_lower h hE

/-- **`<[&[E]] as Concat<E>>::concat` with no abort** (function 87). -/
theorem concatSliceEB :
    ConcatSliceEB.SpecB env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat :=
  ConcatSliceEB.total env _ _ Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.link
    Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.tmpl_eq Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.wf (by decide)
    (by decide) (by decide) (BoolB1a.allocW env hnext) (BoolB1a4.specExtendEW env hnext) (RuntimeT.handleError env)

theorem concatSliceEW :
    HoldsT env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat
      Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (ConcatSliceEB.PreB env)
      (fun regs m r' m' => ConcatSliceET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ConcatSliceEB.csBudget regs m)
      Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := ConcatSliceEB.PreB) (B := ConcatSliceEB.csBudget) (concatSliceEB env hnext)
    (fun hE => concatSliceEB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => ConcatSliceEB.preB_lower h hE

/-- **`Placement::stack_point` with no abort** (function 131). -/
theorem stackPointB :
    StackPointB.specB env (liftProg fns) Idx.Verifier.Multilinear.Placement.StackPoint
      Needs.Verifier.Multilinear.Placement.StackPoint :=
  StackPointB.total env _ _ _ Verifier.Multilinear.Placement.StackPoint.tmpl_eq
    Verifier.Multilinear.Placement.StackPoint.wf (by decide) (by decide)
    (BoolB1bI.selectorPointW env hnext) (concatSliceEW env hnext)

theorem stackPointW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Placement.StackPoint
      Needs.Verifier.Multilinear.Placement.StackPoint (StackPointB.PreB env)
      (fun regs m r' m' => StackPointT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StackPointB.stBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := StackPointB.PreB) (B := StackPointB.stBudget) (stackPointB env hnext)
    (fun hE => stackPointB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => StackPointB.preB_lower h hE

omit hnext in
/-- **`verify_layer`'s projected term with no abort** (function 32). -/
theorem eSumRangeB (hd : FieldT.ClmulTable env)
    (ht : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumRangeB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
      Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 :=
  ESumRangeB.total env _ _ _ Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.tmpl_eq
    Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.wf (by decide) (by decide) (by decide)
    (BoolB1b.eSumProjectB env ht) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

omit hnext in
theorem eSumRangeW (hd : FieldT.ClmulTable env)
    (ht : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
      Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 (ESumRangeB.SumPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ESumRangeB.SumPreB) (B := fun _ _ => 0) (eSumRangeB env hd ht)
    (fun hE => eSumRangeB (env.lowerHeap hE) hd ht) fun _ _ _ _ _ h hE => ESumRangeB.preB_lower h hE

omit hnext in
/-- **`verify_layer`'s bit-position sum with no abort** (function 27). -/
theorem eSumLaneB (hd : FieldT.ClmulTable env) :
    ESumLaneB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3
      Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 :=
  ESumLaneB.total env _ _ _ Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.tmpl_eq
    Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.wf (by decide) (by decide) (BoolB1b.dotB env hd)
    (FieldT.eMul env hd)

omit hnext in
theorem eSumLaneW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3
      Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (ESumLaneB.SumPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ESumLaneB.SumPreB) (B := fun _ _ => 0) (eSumLaneB env hd)
    (fun hE => eSumLaneB (env.lowerHeap hE) hd) fun _ _ _ _ _ h hE => ESumLaneB.preB_lower h hE

section
variable (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
include hd hdiv

/-- **The `multilinear_eval` collect's shunt with no abort** (function 172). -/
theorem shuntEvalB :
    ShuntEvalB.specB env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next :=
  ShuntEvalB.total env _ _ _ Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.wf (by decide)
    (BoolB1bI.multilinearEvalEB env hnext hdiv hd)

theorem shuntEvalW :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next (ShuntEvalB.PreB env)
      (fun regs m r' m' => ShuntEvalT.PostT regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ShuntEvalB.shBudget regs m) ShuntEvalT.OutT :=
  HoldsT.within (Pre := ShuntEvalB.PreB) (B := ShuntEvalB.shBudget) (shuntEvalB env hnext hd hdiv)
    (fun hE => shuntEvalB (env.lowerHeap hE) hnext hd hdiv) fun _ _ _ _ _ h hE => ShuntEvalB.preB_lower h hE

end

end Rv64mc.Table.BoolB1b3

/-- info: 'Rv64mc.Table.BoolB1b3.powersB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.powersB

/-- info: 'Rv64mc.Table.BoolB1b3.powersW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.powersW

/-- info: 'Rv64mc.Table.BoolB1b3.concatVecEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.concatVecEB

/-- info: 'Rv64mc.Table.BoolB1b3.concatVecEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.concatVecEW

/-- info: 'Rv64mc.Table.BoolB1b3.concatSliceEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.concatSliceEB

/-- info: 'Rv64mc.Table.BoolB1b3.concatSliceEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.concatSliceEW

/-- info: 'Rv64mc.Table.BoolB1b3.stackPointB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.stackPointB

/-- info: 'Rv64mc.Table.BoolB1b3.stackPointW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.stackPointW

/-- info: 'Rv64mc.Table.BoolB1b3.eSumRangeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.eSumRangeB

/-- info: 'Rv64mc.Table.BoolB1b3.eSumRangeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.eSumRangeW

/-- info: 'Rv64mc.Table.BoolB1b3.eSumLaneB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.eSumLaneB

/-- info: 'Rv64mc.Table.BoolB1b3.eSumLaneW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.eSumLaneW

/-- info: 'Rv64mc.Table.BoolB1b3.shuntEvalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.shuntEvalB

/-- info: 'Rv64mc.Table.BoolB1b3.shuntEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.shuntEvalW
