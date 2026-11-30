/-
  Rv64mc.Proof.Whir.VerifyWhirB

  `verify_whir::<verify_stacked_opening::{closure#1}>` (`whir.rs` `verify_whir`, function 74) never aborts (`specB`,
  `VerifyWhirB.Lower`) from `PreB`: `VerifyWhirT.PreT` and `CtxB` (the stream `Placed`, no ground challenge waiting,
  the captures' stacked claims fitting a point of `log_n`, the heap holding `vwBudget`). `total` is `Total.total_of`
  with the final level `Fin.fin7B`; `within` its heap use, `NEXT` at most `vwBudget` higher, which `vwBudget_lt`
  bounds below `2^30` with at most `512` stacked claims (`verify_stacked_opening`'s check).

  ## Main results

  * `total`, `within`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Total
import Rv64mc.Proof.Whir.VerifyWhirB.Fin

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` never aborts**, given its callees' no-abort contracts with
    their heap use. -/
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
    (hdc : DcW env p L.deriveConfig.idx nD)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsW env p L.nextScalars.idx nN) (hgc : GcW env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM) (hgo : GoW env p L.rawVecE_GrowOne.idx nE)
    (hsn : SnW env p L.new.idx nSN) (hfh : FhW env p L.fromHalves.idx nF) (hro : RoW env p L.readOod.idx nR)
    (hsq : SqW env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkW env p L.merkle.idx nK)
    (hat : AtW env p L.«at».idx nAt) (hne : NeW env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErW env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrW env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    (hlo : LoW env p L.closure0.idx nL) (hfe : FeW env p L.fromElemGlobal.idx nFE)
    (hsc : ScW env p L.sumcheck.idx nSC) (hcat : CcW env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI) (heb : EbW env p L.closure1.idx nEB)
    (hgw : GwW env p L.evaluate.idx nGW) (hme : MeW env p L.multilinearEvalE.idx nML) :
    specB env p i need :=
  total_of env p i L hp hL hnD hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX hnRs
    hnFr hnGG hnC hdc hal hhe hns hgc hpb hsa hmu hgo hsn hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo hmc
    fun hstk h16 hW hre hpre hCB hexit fp N0 lv =>
      fin7B env p i L hp hL hnN hnG hnQ hnP hnK hnL hnFr hnAt hnNe hnFE hnSC hnCat hnI hnEB hnGW hnML hnM hns hgc
        hsq hpb hmk hlo hfr hat hne hfe hsc hcat hsif heb hgw hme hmu hstk h16 hW hre hpre hCB hexit fp N0 lv

variable {env : Env}

/-- **`verify_whir`'s heap use**: `NEXT` at most `vwBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => VerifyWhirT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + vwBudget regs m) VerifyWhirT.Out :=
  HoldsT.within (Pre := PreB) (B := vwBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.VerifyWhirB

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirB.total
