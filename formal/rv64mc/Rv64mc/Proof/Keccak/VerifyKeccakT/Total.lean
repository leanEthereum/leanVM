/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Total

  `verifier::keccak::verify_keccak` is total (`specT`, in `VerifyKeccakT.Base`): the prologue, then the parts in
  program order, each handing its end state to the next: `Entry` (the checks, the grind, the segment's and the
  lanes' challenges), `Weights` and `Last` (the weights' loop, `last`), `Layers` (the first claim, the layers' loop),
  `Outputs` (the committed outputs' opening), `Inputs` (the inputs' `sumcheck`, opening and slices) and `Tail` (the
  input check, the result), and `Entry.ret_ok` (the epilogue). Safety only.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Entry
import Rv64mc.Proof.Keccak.VerifyKeccakT.Last
import Rv64mc.Proof.Keccak.VerifyKeccakT.Layers
import Rv64mc.Proof.Keccak.VerifyKeccakT.Inputs
import Rv64mc.Proof.Keccak.VerifyKeccakT.Tail3

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **`verify_keccak` is total**: the prologue, then the parts. The static `eq_factors` of the inputs' `sumcheck`
    is in a window and aligned (`hsf`). -/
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
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needBm)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hne : NeSpecT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hvl : VerifyLayerT.specT env p L.verifyLayer.idx needV)
    (hop : OpenT.specT env p L.«open».idx needO)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needSc)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needSs)
    (hml : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx needL)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0) :
    specT env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 2544 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    hpre_25, hpre_26⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
    hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26
  have hn : 2544 ≤ need := by omega
  have hfin := ret_ok env p i L hp hk hpre_3 hn hpre_27 hpre_28 hpre_2
  have h512 := p512 env p i L hp hL hnL hnD hnM hnC hnF hml hdt hne hmul hcc hsf hstop hpre_3 hpre_27 hpre_28 hC
    hfin
  have h441 := p441 env p i L hp hL hnSc hnO hnY hnSs hsc hop hmc hnss heq hstop hpre_3 hpre_27 hpre_28 hC hfin
    h512
  have h742 := outs env p i L hp hL hnO hnN hnM hnC hop hns hmul hcc hstop hpre_3 hpre_27 hpre_28 hC hfin h441
  have h652 := p326 env p i L hp h742 h441
  have h740 := p370 env p i L hp h742
  have hloop := ly_loop env p i L hp hL hnV hvl hstop hpre_3 hpre_27 hpre_28 hC hfin h652
  have h528 := p264 env p i L hp (by omega) hpre_27 hpre_28 hC hfin
    (fun R M h => hloop _ R M ⟨1#64, rfl, h⟩) h740
  have h462 := p231 env p i L hp hL hnK hnV hek hvl hstop hpre_3 hpre_27 hpre_28 hC h528
  have h428 := p214 env p i L hp hL hnN hns hstop hpre_3 hpre_27 hpre_28 hC hfin h462
  have h228 := p114 env p i L hp hL hnA hnH hnR hnBm hnP hnK hnD hnM hnF hal hhe hrs hbm hpb hek hdt hmul hsf
    hstop hpre_3 hpre_27 hpre_28 hC h428
  have h206 := p103 env p i L hp hL hnS hnK hsa hek hstop hpre_3 hpre_27 hpre_28 hC h228
  have h162 := p81 env p i L hp hL hnS hnC hsa hcc hstop hpre_3 hpre_27 hpre_28 hC h206
  have h28 := ent_ok env p i L hp hL hnB hnG hgb hgc hstop hpre_3 hpre_27 hpre_28 hC hfin h162
  refine h28 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  clear hstop hk h28 h162 h206 h228 h428 h462 h528 hloop h740 h652 h742 h441 h512 hfin hgb hgc hsa hcc hek hal
    hhe hrs hbm hpb hdt hne hmul hsf hns hvl hop hsc hmc hnss hml heq
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

end Rv64mc.Proof.Keccak.VerifyKeccakT

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakT.total
