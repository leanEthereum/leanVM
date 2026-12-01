/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidLevel

  `verify_whir::<verify_stacked_opening::{closure#1}>`: one level of the level loop (template steps 51 to 623): from
  the loop's head at level `lv` (`VInv lv`, program counter 102) through the level's start (`lvl_ok`), the round loop
  (`rloop`), `Subspace::new` and the final-level test (`sn_ok`), then at a non-final level parts 6a (`ns1_ok` to
  `qs_ok`), the query loop (`qloop`) and the level's end (`gl1_ok` to `le_ok`): to the head at level `lv + 1`, the
  final level's entry (program counter 1298), the exit, or an abort.

  ## Main results

  * `level_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidX

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **One level**: from the level loop's head at level `lv`, to its head at level `lv + 1`, the final level's
    entry with `BInv` and the level the last, the exit, or an abort. -/
theorem level_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need)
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
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInv env ret top regs m (lv + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, VInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hqe := gl1_ok env p i L hp hL hnM hnGG hmu hggo hstop hstk h16 hW hre hpre
    (p1_ok env p i L hp hL h704 h16 hW hre hpre
      (p2_ok env p i L hp hL hnM hnGG hmu hggo hstop hstk h16 hW hre hpre
        (p3_ok env p i L hp hL h704 h16 hW hre hpre
          (le_ok env p i L hp hL hnC hmc hstk h16 hW hre hpre hexit hlv))))
  have hnf := ns1_ok env p i L hp hL hnN hns hstop hstk h16 hW hre hpre
    (fh_ok env p i L hp hL hnF hnP hfh hpb hstop hstk h16 hW hre hpre hexit
      (ns3_ok env p i L hp hL hnN hns hstop hstk h16 hW hre hpre
        (ro_ok env p i L hp hL hnR hro hstop hstk h16 hW hre hpre hexit
          (gc1_ok env p i L hp hL hnG hgc hstop hstk h16 hW hre hpre hexit
            (sq_ok env p i L hp hL hnQ hnP hsq hpb hstop hstk h16 hW hre hpre hexit
              (pw_ok env p i L hp hL hnS hnW hsa hpw hstop hstk h16 hW hre hpre hexit
                (mk_ok env p i L hp hL hnK hmk hstop hstk h16 hW hre hpre
                  (qs_ok env p i L hp hL h704 h16 hW hre hpre hexit
                    (qloop env p i L hp hL hnAt hnNe hnB hnP hnX hnA hnH hnRs hnFr hnM hat hne hbm hpb her hal hhe
                      hres hfr hmu hstop hstk h16 hW hre hpre hqe) hqe))))))))
  have haf := sn_ok env p i L hp hL hnSN hsn hstop hstk h16 hW hre hpre hfin hnf
  exact lvl_ok env p i L hp hL hnA hnH hal hhe hstop hstk h16 hW hre hpre
    (fun R M h => rloop env p i L hp hL hnN hnG hnP hnS hnM hnE hns hgc hpb hsa hmu hgo hstop hstk h16 hW hre hpre
      hexit haf 0 R M h) haf

end Rv64mc.Proof.Whir.VerifyWhirT
