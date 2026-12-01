/-
  Rv64mc.Table.BoolB2b5

  Wave 8's track B2b, fifth batch, at the image (`liftProg Gen.fns`): `verify_keccak` (function 60) never aborts
  (`verifyKeccakB`, `VerifyKeccakB.specB`) and its heap use `vkBudget` (`verifyKeccakW`), over its callees in the
  forms its no-abort proof takes (`calleesW`: each its existing second contract with heap use, `grinding_bits`'
  through `BoolB2b4.gbW`), `verify_layer`'s and `open`'s no-abort contracts with their heap use (`BoolB2b4`,
  `BoolB2b3`) and the static `eq_factors` (`TranscriptT7b.eqFactorsStatic`). Open hypotheses: environment facts only.

  ## Main results

  * `calleesW`, `verifyKeccakB`, `verifyKeccakW`
-/

import Rv64mc.Table.BoolB2b4
import Rv64mc.Table.BoolB2b3
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1b
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Proof.Keccak.VerifyKeccakB

namespace Rv64mc.Table.BoolB2b5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
include hnext hd hk hdiv

/-- **`verify_keccak`'s callees in `VerifyKeccakB`'s forms**, from their `Table` theorems (`verify_layer`'s and
    `open`'s apart). -/
theorem calleesW :
    VerifyKeccakB.GcW env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
        Needs.Verifier.Transcript.Transcript.GrindCheck ∧
      VerifyKeccakB.SasW env (liftProg fns) Idx.Verifier.Transcript.Transcript.Samples
        Needs.Verifier.Transcript.Transcript.Samples ∧
      VerifyKeccakB.CcW env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat
        Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat ∧
      OpenB.EkW env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel ∧
      VerifyKeccakB.AlW env (liftProg fns) Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc
        Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc ∧
      Runtime.ReserveB.ReserveSpecBW env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve ∧
      VerifyKeccakB.BmW env (liftProg fns) Idx.Verifier.Field.BaseMul Needs.Verifier.Field.BaseMul ∧
      VerifyKeccakB.DtW env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot ∧
      Transcript.SumcheckRoundPolyB.MulW env (liftProg fns) Idx.Verifier.Field.E.AsMul.Mul
        Needs.Verifier.Field.E.AsMul.Mul ∧
      VerifyKeccakB.NxW env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
        Needs.Verifier.Transcript.Transcript.NextScalar ∧
      OpenB.ScW env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck ∧
      VerifyKeccakB.McW env (liftProg fns) Idx.Memcpy Needs.Memcpy ∧
      VerifyLayerB.NsW env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
        Needs.Verifier.Transcript.Transcript.NextScalars ∧
      VerifyKeccakB.MlW env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
        Needs.Verifier.Multilinear.MultilinearEvalE :=
  ⟨BoolB1c.grindCheckW env hk, BoolB1c.samplesW env hk hnext, BoolB1b3.concatSliceEW env hnext,
    BoolB1bI.eqKernelW env hnext hdiv hd, BoolB1a.allocW env hnext, BoolB1a.reserveEW env hnext,
    BoolB1a.baseMulW env hd, BoolB1b.dotSafeW env hd, BoolB1c4.eMulW env hd, BoolB1c.nextScalarW env hk,
    BoolB1c4.sumcheckW env hk hnext hd, BoolB1a.memcpyN env, BoolB2b2.nextScalarsWE env hk hnext,
    BoolB1bI.multilinearEvalEW env hnext hdiv hd⟩

variable (hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
  (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
    Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
  (hfo : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
      Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
  (hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)])
  (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
    Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
  (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
    Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
  (hrho : Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
  (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
    Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
  (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hpr hemb hfo hlc hpi hrhoD hrho hmagic hfe

/-- **`verify_keccak` with no abort** (function 60). -/
theorem verifyKeccakB :
    VerifyKeccakB.specB env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak :=
  have hw := calleesW env hnext hd hk hdiv
  VerifyKeccakB.totalB env _ _ _ Verifier.Keccak.VerifyKeccak.tmpl_eq Verifier.Keccak.VerifyKeccak.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (BoolB2b4.gbW env) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 (RuntimeT.handleError env) hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 (RuntimeT.panicBoundsCheck env) hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1
    (RuntimeT.sliceIndexFail env) hw.2.2.2.2.2.2.2.2.2.1
    (BoolB2b4.verifyLayerW env hnext hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic)
    (BoolB2b3.openW env hnext hd hk hdiv hfe) hw.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by
      rw [show Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.hi +
        Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.lo = Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.1)

/-- **`verify_keccak`'s heap use**: `NEXT` at most `vkBudget` higher. -/
theorem verifyKeccakW :
    HoldsT env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak
      (VerifyKeccakB.PreB env)
      (fun regs m r' m' => VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + VerifyKeccakB.vkBudget regs m) VerifyKeccakT.Out :=
  VerifyKeccakB.within (verifyKeccakB env hnext hd hk hdiv hpr hemb hfo hlc hpi hrhoD hrho hmagic hfe)
    fun hE => verifyKeccakB (env.lowerHeap hE) hnext hd hk hdiv hpr hemb hfo hlc hpi hrhoD hrho hmagic hfe

end Rv64mc.Table.BoolB2b5

/-- info: 'Rv64mc.Table.BoolB2b5.calleesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b5.calleesW

/-- info: 'Rv64mc.Table.BoolB2b5.verifyKeccakB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b5.verifyKeccakB

/-- info: 'Rv64mc.Table.BoolB2b5.verifyKeccakW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b5.verifyKeccakW
