/-
  Rv64mc.Proof.Whir.VerifyWhirT

  `verify_whir::<verify_stacked_opening::{closure#1}>` (`whir.rs` `verify_whir`, function 74) is total (`specT`,
  `VerifyWhirT.Defs`): the level loop is `Total.loop` over `VInv` with `2^64 - lv` as the measure (`vloop`), each
  level `MidLevel.level_ok` with the final level `FinQ.fin7`; `total` composes the prologue (template steps 0 to 13),
  `Entry.ent_ok`, the loop and `Exit.exit_ok`.

  ## Main results

  * `vloop`, `total`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidLevel
import Rv64mc.Proof.Whir.VerifyWhirT.FinQ
import Rv64mc.Proof.Whir.VerifyWhirT.Exit

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The level loop**: from its head at any level with `VInv`, total, by `Total.loop` on `2^64 - lv` (`VInv`
    bounds the level by the levels' count, a word); each level is `level_ok`, the final level `fin7`. -/
theorem vloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC nL nFE nSC nCat nI nEB nGW
      nML : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need) (hnL : 704 + nL ≤ need) (hnFE : 704 + nFE ≤ need)
    (hnSC : 704 + nSC ≤ need) (hnCat : 704 + nCat ≤ need) (hnI : 704 + nI ≤ need) (hnEB : 704 + nEB ≤ need)
    (hnGW : 704 + nGW ≤ need) (hnML : 704 + nML ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx nN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : Transcript.SampleT.specT env p L.sample.idx nS)
    (hmu : Field.EMulT.specT env p L.mul.idx nM)
    (hgo : GrowOneSpecT env Layouts.E.byteAlign Layouts.E.byteSize p L.rawVecE_GrowOne.idx nE)
    (hsn : SubspaceNewT.specT env p L.new.idx nSN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx nF)
    (hro : ReadOodT.specT env p L.readOod.idx nR) (hsq : SampleQueriesT.specT env p L.sampleQueries.idx nQ)
    (hpw : Field.PowersT.SpecT env p L.powers.idx nW) (hmk : Transcript.MerkleT.specT env p L.merkle.idx nK)
    (hat : SubspaceAtT.specT env p L.«at».idx nAt) (hne : NovelEvalT.specT env p L.novelEval.idx nNe)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx nB) (her : ExtRowT.specT env p L.extRow.idx nX)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nRs)
    (hfr : FoldRowT.specT env p L.foldRow.idx nFr)
    (hggo : GrowOneSpecT env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize p
      L.rawVecGluedClaim_GrowOne.idx nGG)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx nC)
    (hlo : LanesOfT.specT env p L.closure0.idx nL)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx nFE)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx nSC)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI)
    (heb : EvaluateBasisT.specT env p L.closure1.idx nEB)
    (hgw : GluedWeightEvaluateT.specT env p L.evaluate.idx nGW)
    (hme : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx nML)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ lv R M, VInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have hfin := fun lv => fin7 env p i L hp hL hnN hnG hnQ hnP hnK hnL hnFr hnAt hnNe hnFE hnSC hnCat hnI hnEB hnGW
    hnML hnM hns hgc hsq hpb hmk hlo hfr hat hne hfe hsc hcat hsif heb hgw hme hmu hstop hstk h16 hW hre hpre
    (lv := lv) hexit
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ lv, VInv env ret top regs m lv R M ∧ k = 2 ^ 64 - lv)
    fun k R M ⟨lv, hV, hk⟩ ih => by
      have hlt : lv < 2 ^ 64 := lt_of_lt_of_le hV.2.2.2.2.2.2.1 (BitVec.isLt _).le
      exact level_ok env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX
        hnRs hnFr hnGG hnC hal hhe hns hgc hpb hsa hmu hgo hsn hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo
        hmc hstop hstk h16 hW hre hpre hexit (fun R' M' h => ih _ R' M' (by omega) ⟨lv + 1, h, rfl⟩) (hfin lv)
        R M hV
  exact fun lv R M h => key _ R M ⟨lv, h, rfl⟩

set_option rv_sym.heap true in
/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` is total**: the prologue (the frame, the thirteen saved
    registers), then `ent_ok` with the exit `exit_ok` and the level loop `vloop` at level `0`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nD nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC nL nFE nSC nCat nI nEB nGW
      nML : Nat} (hnD : 704 + nD ≤ need)
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need) (hnL : 704 + nL ≤ need) (hnFE : 704 + nFE ≤ need)
    (hnSC : 704 + nSC ≤ need) (hnCat : 704 + nCat ≤ need) (hnI : 704 + nI ≤ need) (hnEB : 704 + nEB ≤ need)
    (hnGW : 704 + nGW ≤ need) (hnML : 704 + nML ≤ need)
    (hdc : DeriveConfigT.specT env p L.deriveConfig.idx nD)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx nN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : Transcript.SampleT.specT env p L.sample.idx nS)
    (hmu : Field.EMulT.specT env p L.mul.idx nM)
    (hgo : GrowOneSpecT env Layouts.E.byteAlign Layouts.E.byteSize p L.rawVecE_GrowOne.idx nE)
    (hsn : SubspaceNewT.specT env p L.new.idx nSN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx nF)
    (hro : ReadOodT.specT env p L.readOod.idx nR) (hsq : SampleQueriesT.specT env p L.sampleQueries.idx nQ)
    (hpw : Field.PowersT.SpecT env p L.powers.idx nW) (hmk : Transcript.MerkleT.specT env p L.merkle.idx nK)
    (hat : SubspaceAtT.specT env p L.«at».idx nAt) (hne : NovelEvalT.specT env p L.novelEval.idx nNe)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx nB) (her : ExtRowT.specT env p L.extRow.idx nX)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nRs)
    (hfr : FoldRowT.specT env p L.foldRow.idx nFr)
    (hggo : GrowOneSpecT env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize p
      L.rawVecGluedClaim_GrowOne.idx nGG)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx nC)
    (hlo : LanesOfT.specT env p L.closure0.idx nL)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx nFE)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx nSC)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI)
    (heb : EvaluateBasisT.specT env p L.closure1.idx nEB)
    (hgw : GluedWeightEvaluateT.specT env p L.evaluate.idx nGW)
    (hme : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx nML)
 :
    specT env p i need := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, hP, h16⟩, hW⟩ := hpre
  have hP' := PLift.up hP
  clear hP
  have hE : regs .x1 = ret ∧ regs .x2 = top := ⟨hra, hsp⟩
  rv_introT hE
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  rv_symT hp stop [28] with [hL, hlim]
  have hP := hP'.down
  have hO : OwnedT env m top (regs .x10) := hsp ▸ hP.2.1
  refine ent_ok env p i L hp hL hnD hdc hstop hstk h16 hW hsp hP
    (exit_ok env p i L hp hk hstk (by omega) h16 hW hsp)
    (vloop env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX hnRs hnFr
      hnGG hnC hnL hnFE hnSC hnCat hnI hnEB hnGW hnML hal hhe hns hgc hpb hsa hmu hgo hsn hfh hro hsq hpw hmk hat
      hne hbm her hres hfr hggo hmc hlo hfe hsc hcat hsif heb hgw hme hstop hstk h16 hW hsp hP
      (exit_ok env p i L hp hk hstk (by omega) h16 hW hsp) 0) _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.2

end Rv64mc.Proof.Whir.VerifyWhirT

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirT.total
