/-
  Rv64mc.Proof.Keccak.VerifyKeccakW

  `verifier::keccak::verify_keccak` computes `Model.verifyKeccakRust` (`total`): the functional total contract
  `FnT`, two-sided (`Err` exactly where the model's run is `none`), from `VerifyKeccakT`'s prologue and the parts
  with values, composed at the joins of `VerifyKeccakW.Defs`: `Ent` (labels 14 to 114: the shape check, the grind,
  the segment's and the lanes' challenges), `Mid` (to 264: the weights, `last`, `committed`, the first claim and
  layer), `Lay` (to 441: the layers' loop, the committed outputs' opening), `Inp` (to the return: the inputs'
  `sumcheck`, opening and slices, the check, the result), and `ret_okW`.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Ent
import Rv64mc.Proof.Keccak.VerifyKeccakW.Mid
import Rv64mc.Proof.Keccak.VerifyKeccakW.LayW
import Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **`verify_keccak` computes `Model.verifyKeccakRust`**: the prologue, then the parts with values. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needG needS needC needK needA needH needR needBm needP needD needM needF needN needV needO needSc
      needY needSs needL : Nat}
    (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need)
    (hnC : 2544 + needC ≤ need) (hnK : 2544 + needK ≤ need) (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnBm : 2544 + needBm ≤ need)
    (hnP : 2544 + needP ≤ need) (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnF : 2544 + needF ≤ need) (hnN : 2544 + needN ≤ need) (hnV : 2544 + needV ≤ need)
    (hnO : 2544 + needO ≤ need) (hnSc : 2544 + needSc ≤ need) (hnY : 2544 + needY ≤ need)
    (hnSs : 2544 + needSs ≤ need) (hnL : 2544 + needL ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.SumcheckRoundPolyW.GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needBm)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    (hop : OpenW.FnT env p L.«open».idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needSc)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needSs)
    (hnssP : NextScalars.spec env p L.nextScalars.idx needSs)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none)) :
    FnT env p i need := by
  intro t inst output
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 2544 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    hpre_25, hpre_26⟩
  have hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m := ⟨hpre_27, ⟨⟨hpre_28, hpre_29⟩,
    ⟨hpre_30, hpre_31⟩, hpre_32, hpre_33, hpre_34⟩, ⟨hpre_35, hpre_36⟩, hpre_37, hpre_38, hpre_39, hpre_40, hpre_41⟩
  have hTt := hpre_27
  have h35 := hpre_35
  have hT : top.toNat ≤ (regs .x11).toNat := hpre_2 ▸ hpre_28
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
    hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32
    hpre_33 hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hn : 2544 ≤ need := by omega
  have hfin := ret_okW env p i L hp hk hpre_3 hn hpre_42 hpre_43 hpre_2
  have h28 := entW2 env p i L hp hL hnB hnG hnS hnC hnK hgb hgc hsa hsP hcc hek hstop hpre_3 hpre_42 hpre_43 hC hP
    hpre_2 hfin fun R M h => midW env p i L hp hL hnA hnH hnR hnBm hnP hnK hnD hnM hnF hnN hnV hal hhe hrs hbm hpb
      hek hdt hmul hsf hns hnsP hvl hstop hpre_3 hpre_42 hpre_43 hC hP hpre_2 h.2 hfin
      (layW env p i L hp hL hnV hnO hnN hnM hnC hvl hop hns hnsP hmul hcc hstop hpre_3 hpre_42 hpre_43 hC hP hpre_2
        h.2 hfin (inpW env p i L hp hL hnSc hnO hnY hnSs hnL hnD hnM hnC hnF hsc hop hmc hnss hnssP hml hdt hmul hcc
          hsf heq hzS hstop hpre_3 hpre_42 hpre_43 hC hP hpre_2 h.2 hfin)) R M h.1
  refine h28 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, (by simp only [Tactic.rf]; exact h35.symm), rfl,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hF : VerifyLayerW.FK env top (fun _ => False) m (((((((((((((m.setMem (top + 18446744073709551608#64)
        ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64)
        (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64)
        (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64)
        (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem (top + 18446744073709551544#64)
        (regs .x23)).setMem (top + 18446744073709551536#64) (regs .x24)).setMem (top + 18446744073709551528#64)
        (regs .x25)).setMem (top + 18446744073709551520#64) (regs .x26)).setMem (top + 18446744073709551512#64)
        (regs .x27)) := by
      refine VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store VerifyLayerW.FK.refl ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_
      all_goals decide
    exact VerifyLayerW.tr_keep hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hC.tO) (by rw [hF.1])
      fun b hb => hF.2 b (hb.elim .inl fun h => .inr (.inl h))
end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.total
