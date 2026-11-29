/-
  Rv64mc.Table.BoolB2b4

  Wave 8's track B2b, fourth batch, at the image (`liftProg Gen.fns`): `keccak::verify_layer` (function 138) never
  aborts (`verifyLayerB`, `VerifyLayerB.specB`) and its heap use `vlBudget` (`verifyLayerW`), over its callees in the
  forms its no-abort proof takes (`calleesW`: each its existing second contract with heap use; `gbW`: `grinding_bits`'
  total contract with its heap use `0`), the round constants from `keccak tables` (`hk`, as `KeccakT7d2`) and the
  static `eq_factors` (`TranscriptT7b.eqFactorsStatic`). Open hypotheses: environment facts only.

  ## Main results

  * `gbW`, `calleesW`, `verifyLayerB`, `verifyLayerW`
-/

import Rv64mc.Table.BoolB2b
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.BoolB1b
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Proof.Keccak.VerifyLayerB
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.BoolB2b4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak

variable (env : Env)

/-- **`grinding_bits` keeps `NEXT`** (budget `0`). -/
theorem gbW : VerifyLayerB.GbW env (liftProg fns) Idx.Verifier.Transcript.GrindingBits
    Needs.Verifier.Transcript.GrindingBits :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (TranscriptT.grindingBits env)
    (fun hE => TranscriptT.grindingBits (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
  (hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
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
include hnext hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic

/-- **`verify_layer`'s callees in `VerifyLayerB`'s forms**, from their `Table` theorems. -/
theorem calleesW :
    VerifyLayerB.NsW env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
        Needs.Verifier.Transcript.Transcript.NextScalars ∧
      VerifyLayerB.SrW env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
        Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 ∧
      OpenB.EkW env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel ∧
      VerifyLayerB.RbW env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21
        Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 ∧
      Transcript.SumcheckRoundPolyB.MulW env (liftProg fns) Idx.Verifier.Field.E.AsMul.Mul
        Needs.Verifier.Field.E.AsMul.Mul ∧
      Transcript.SumcheckRoundPolyB.SumW env (liftProg fns) Idx.Verifier.Field.E.SumCopiedIterE
        Needs.Verifier.Field.E.SumCopiedIterE ∧
      VerifyLayerB.GcW env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
        Needs.Verifier.Transcript.Transcript.GrindCheck ∧
      VerifyLayerB.SaW env (liftProg fns) Idx.Verifier.Transcript.Sponge.Sample
        Needs.Verifier.Transcript.Sponge.Sample ∧
      VerifyLayerB.IwW env (liftProg fns) Idx.Verifier.Keccak.InstanceWeights Needs.Verifier.Keccak.InstanceWeights ∧
      VerifyLayerB.PeW env (liftProg fns) Idx.Verifier.Multilinear.PolyEval Needs.Verifier.Multilinear.PolyEval ∧
      VerifyLayerB.FoW env (liftProg fns)
        Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
        Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter ∧
      OpenB.ScW env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck ∧
      VerifyLayerB.SlW env (liftProg fns) Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3
        Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 ∧
      VerifyLayerB.TfW env (liftProg fns) Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d
        Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d ∧
      VerifyLayerB.FiW env (liftProg fns)
        Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter
        Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter ∧
      VerifyLayerB.LtW env (liftProg fns) Idx.Verifier.Keccak.LinearTransposeE
        Needs.Verifier.Keccak.LinearTransposeE :=
  ⟨BoolB2b2.nextScalarsWE env hk hnext, BoolB1b3.eSumRangeW env hd hpr, BoolB1bI.eqKernelW env hnext hdiv hd,
    BoolB1b.eSumRcBitsW env, BoolB1c4.eMulW env hd, BoolB1c4.eSumCopiedW env, BoolB1c.grindCheckW env hk,
    BoolB1c.sampleW env hk, BoolB2b.instanceWeightsW env hd hemb hnext, BoolB1b.polyEvalW env hd,
    BoolB1a4.fromIterOptionEW env hnext hfo, BoolB1c4.sumcheckW env hk hnext hd, BoolB1b3.eSumLaneW env hd,
    BoolB2b.tryFromFnLanesW env hd hlc, BoolB1a4.fromIterEW env hnext hd,
    BoolB2b.linearTransposeW env hnext hpi hrhoD hrho hmagic⟩

/-- **`keccak::verify_layer` with no abort** (function 138). -/
theorem verifyLayerB :
    VerifyLayerB.specB env (liftProg fns) Idx.Verifier.Keccak.VerifyLayer Needs.Verifier.Keccak.VerifyLayer :=
  have hrc : VerifyLayerT.RcTab env Verifier.Keccak.VerifyLayer.link := by
    intro t ht k hk'
    rw [List.mem_singleton] at ht
    subst ht
    have e1 : Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.hi + Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.lo
        = Verifier.Hash.KeccakF.link.d_c192_f8e6964a.hi + Verifier.Hash.KeccakF.link.d_c192_f8e6964a.lo := by decide
    have e2 : Verifier.Keccak.VerifyLayer.d_c192_f8e6964a_words = Verifier.Hash.KeccakF.d_c192_f8e6964a_words := by
      decide
    simp only [e1, e2] at hk' ⊢
    exact hk _ List.mem_cons_self k hk'
  have hw := calleesW env hnext hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic
  VerifyLayerB.totalB env _ _ _ Verifier.Keccak.VerifyLayer.tmpl_eq Verifier.Keccak.VerifyLayer.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hw.1 hw.2.1 hw.2.2.1 (RuntimeT.sliceIndexFail env) (RuntimeT.panicBoundsCheck env) hw.2.2.2.1 hw.2.2.2.2.1
    hw.2.2.2.2.2.1 (gbW env) hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hrc
    (by
      rw [show Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.hi +
        Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.lo = Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.2)

/-- **`keccak::verify_layer`'s heap use**: `NEXT` at most `vlBudget` higher. -/
theorem verifyLayerW :
    HoldsT env (liftProg fns) Idx.Verifier.Keccak.VerifyLayer Needs.Verifier.Keccak.VerifyLayer
      (VerifyLayerB.PreB env)
      (fun regs m r' m' => VerifyLayerB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + VerifyLayerB.vlBudget regs m) VerifyLayerT.Out :=
  VerifyLayerB.within (verifyLayerB env hnext hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic)
    fun hE => verifyLayerB (env.lowerHeap hE) hnext hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic

end Rv64mc.Table.BoolB2b4

/-- info: 'Rv64mc.Table.BoolB2b4.gbW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b4.gbW

/-- info: 'Rv64mc.Table.BoolB2b4.calleesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b4.calleesW

/-- info: 'Rv64mc.Table.BoolB2b4.verifyLayerB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b4.verifyLayerB

/-- info: 'Rv64mc.Table.BoolB2b4.verifyLayerW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b4.verifyLayerW
