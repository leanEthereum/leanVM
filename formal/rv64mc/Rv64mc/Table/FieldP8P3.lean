/-
  Rv64mc.Table.FieldP8P3

  The `E::sum` closures' functional total contracts and windowed partial contracts at the image
  (`liftProg Gen.fns`): each function's functional total theorem at its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems, and the windowed partial contract from it by `ofT`. Left as
  hypotheses: the environment's facts the callees take.

  ## Main results

  * `eSumU16F`, `eSumU16W`, `eSumRcBitsF`, `eSumRcBitsW`, `eSumEmbedBitsF`, `eSumEmbedBitsW`, `eSumProjectF`,
    `eSumProjectW`, `sumChainF`, `sumChainW`, `eSumNovelF`,
    `eSumNovelW`, `eSumRangeF`, `eSumRangeW`,
    `eSumBlockF`, `eSumBlockW`, `eSumFormF`, `eSumFormW`, `eSumLaneF`,
    `eSumLaneW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Field.ESumU16W
import Rv64mc.Proof.Field.ESumRcBitsW
import Rv64mc.Proof.Field.ESumEmbedBitsW
import Rv64mc.Proof.Field.ESumProjectW
import Rv64mc.Proof.Field.SumChainW
import Rv64mc.Proof.Field.ESumNovelW
import Rv64mc.Proof.Field.ESumRangeW
import Rv64mc.Proof.Field.ESumBlockW
import Rv64mc.Proof.Field.ESumFormW
import Rv64mc.Proof.Field.ESumLaneW
import Rv64mc.Table.DotT2
import Rv64mc.Table.FieldT
import Rv64mc.Gen.Needs
import Rv64mc.Gen.Link.Verifier.Field.E

namespace Rv64mc.Table.FieldP8P3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Field

variable (env : Env)

/-- `Bytecode::evaluate`'s inner sum (function 26) computes its sum. -/
theorem eSumU16F :
    ESumU16W.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9
      Needs.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9 :=
  ESumU16W.total env _ _ _ Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9.tmpl_eq
    Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9.wf (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

/-- **Its windowed partial contract.** -/
theorem eSumU16W :
    ESumU16W.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9
      Needs.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9 :=
  ESumU16W.ofT (eSumU16F env)

/-- `verify_layer`'s iota sum (function 31) computes its sum. -/
theorem eSumRcBitsF :
    ESumRcBitsW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 :=
  ESumRcBitsW.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21.wf (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

/-- **Its windowed partial contract.** -/
theorem eSumRcBitsW :
    ESumRcBitsW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 :=
  ESumRcBitsW.ofT (eSumRcBitsF env)

/-- `instance_weights`' sum (function 30) computes `ESumBits`'s sum. -/
theorem eSumEmbedBitsF :
    ESumEmbedBitsW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea :=
  ESumEmbedBitsW.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea.wf (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

/-- **`ESumBits`'s contract, windowed, under the safety precondition.** -/
theorem eSumEmbedBitsW :
    ESumEmbedBitsW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea :=
  ESumEmbedBitsW.ofT (eSumEmbedBitsF env)

/-- `verify_layer`'s functional term (function 29) computes its sum. -/
theorem eSumProjectF (hd : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumProjectW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 :=
  ESumProjectW.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.wf hd
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

/-- **Its windowed partial contract.** -/
theorem eSumProjectW (hd : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumProjectW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 :=
  ESumProjectW.ofT (eSumProjectF env hd)

/-- `verify_bus_balance`'s ones padding (function 34) computes its sum. -/
theorem sumChainF : SumChainW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumChainIntoIterEIntoIterE
    Needs.Verifier.Field.E.SumChainIntoIterEIntoIterE :=
  fun xs ys => HoldsT.mono_need (SumChainW.total Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq xs ys) (by decide)

/-- **Its windowed partial contract.** -/
theorem sumChainW : SumChainW.specW env (liftProg fns) Idx.Verifier.Field.E.SumChainIntoIterEIntoIterE
    Needs.Verifier.Field.E.SumChainIntoIterEIntoIterE :=
  SumChainW.ofT (sumChainF env)

/-- `novel_eval`'s sum (function 18) computes its sum. -/
theorem eSumNovelF (hd : FieldT.ClmulTable env) :
    ESumNovelW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0
      Needs.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0 :=
  ESumNovelW.total env _ _ _ Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0.tmpl_eq
    Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0.wf (by decide) (FieldT.baseMul env hd)

/-- **Its windowed partial contract.** -/
theorem eSumNovelW (hd : FieldT.ClmulTable env) :
    ESumNovelW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0
      Needs.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0 :=
  ESumNovelW.ofT (eSumNovelF env hd)

/-- `verify_layer`'s projected term (function 32) computes its sum. -/
theorem eSumRangeF (hd : FieldT.ClmulTable env)
    (ht : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumRangeW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
      Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 :=
  ESumRangeW.total env _ _ _ Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.tmpl_eq
    Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.wf (by decide) (by decide) (by decide)
    (eSumProjectF env ht) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem eSumRangeW (hd : FieldT.ClmulTable env)
    (ht : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumRangeW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
      Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 :=
  ESumRangeW.ofT (eSumRangeF env hd ht)

/-- `Bytecode::evaluate`'s block value (function 24) computes its sum. -/
theorem eSumBlockF (hd : FieldT.ClmulTable env) :
    ESumBlockW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813
      Needs.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813 :=
  ESumBlockW.total env _ _ _ Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813.tmpl_eq
    Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813.wf (by decide) (by decide) (eSumU16F env)
    (FieldT.baseMul env hd)

/-- **Its windowed partial contract.** -/
theorem eSumBlockW (hd : FieldT.ClmulTable env) :
    ESumBlockW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813
      Needs.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813 :=
  ESumBlockW.ofT (eSumBlockF env hd)

/-- `Form::evaluate`'s sum (function 33) computes its sum. -/
theorem eSumFormF (hd : FieldT.ClmulTable env) :
    ESumFormW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
      Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 :=
  ESumFormW.total env _ _ _ Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.tmpl_eq
    Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem eSumFormW (hd : FieldT.ClmulTable env) :
    ESumFormW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
      Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 :=
  ESumFormW.ofT (eSumFormF env hd)

/-- `verify_layer`'s bit-position sum (function 27) computes its sum wherever every `dot` has a value. -/
theorem eSumLaneF (hd : FieldT.ClmulTable env) :
    ESumLaneW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3
      Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 :=
  ESumLaneW.total env _ _ _ Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.tmpl_eq
    Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.wf (by decide) (by decide) (DotT2.dotOwn env hd)
    (FieldT.eMul env hd)

/-- **Its windowed partial contract.** -/
theorem eSumLaneW (hd : FieldT.ClmulTable env) :
    ESumLaneW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3
      Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 :=
  ESumLaneW.ofT (eSumLaneF env hd)

end Rv64mc.Table.FieldP8P3

/-- info: 'Rv64mc.Table.FieldP8P3.eSumU16F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumU16F

/-- info: 'Rv64mc.Table.FieldP8P3.eSumU16W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumU16W

/-- info: 'Rv64mc.Table.FieldP8P3.eSumRcBitsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumRcBitsF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumRcBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumRcBitsW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumEmbedBitsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumEmbedBitsF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumEmbedBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumEmbedBitsW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumProjectF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumProjectF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumProjectW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumProjectW

/-- info: 'Rv64mc.Table.FieldP8P3.sumChainF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.sumChainF

/-- info: 'Rv64mc.Table.FieldP8P3.sumChainW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.sumChainW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumNovelF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumNovelF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumNovelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumNovelW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumRangeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumRangeF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumRangeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumRangeW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumBlockF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumBlockF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumBlockW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumBlockW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumFormF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumFormF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumFormW

/-- info: 'Rv64mc.Table.FieldP8P3.eSumLaneF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumLaneF

/-- info: 'Rv64mc.Table.FieldP8P3.eSumLaneW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3.eSumLaneW
