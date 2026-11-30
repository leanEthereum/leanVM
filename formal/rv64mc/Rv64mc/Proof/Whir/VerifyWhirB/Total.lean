/-
  Rv64mc.Proof.Whir.VerifyWhirB.Total

  `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) with no abort, given its final level
  (`total_of`): the prologue (template steps 0 to 13), `Entry.ent_okB`, the level loop `Loop.vloopB` and
  `VerifyWhirT.exit_ok` (the `Ok` exit needs no ground tag: after `verify_whir`, `verify_stacked_opening` returns and
  `walk` calls only `transcript.finish()`, which reads no sponge).

  ## Main results

  * `total_of`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Loop
import Rv64mc.Proof.Whir.VerifyWhirB.Entry
import Rv64mc.Proof.Whir.VerifyWhirB.Lower
import Rv64mc.Proof.Whir.VerifyWhirT.Exit

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` with no abort, given its final level** (`hfin`, at every
    level, the level loop's head facts and the entry's): the prologue, `ent_okB` with the exit `exit_ok` and the
    level loop `vloopB` at level `0`. -/
theorem total_of (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nD nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC : Nat}
    (hnD : 704 + nD ≤ need)
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need)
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
    (hfin : ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
      {m : MachineState}, env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m →
      regs .x2 = top → VerifyWhirT.PreT env regs m → CtxB env regs m →
      (∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) →
      ∀ fp N0 lv R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
        X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩) :
    specB env p i need := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, ⟨hP, hCB⟩, h16⟩, hW⟩ := hpre
  have hP' := PLift.up hP
  have hCB' := PLift.up hCB
  clear hP hCB
  have hE : regs .x1 = ret ∧ regs .x2 = top := ⟨hra, hsp⟩
  rv_introT hE
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  rv_symT hp stop [28] with [hL, hlim]
  have hP := hP'.down
  have hCB := hCB'.down
  have hO : OwnedT env m top (regs .x10) := hsp ▸ hP.2.1
  have hex := VerifyWhirT.exit_ok env p i L hp hk hstk (by omega) h16 hW hsp
  refine ent_okB env p i L hp hL hnD hdc hstk h16 hW hsp hP hex
    (fun fp N0 => vloopB env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB
      hnX hnRs hnFr hnGG hnC hal hhe hns hgc hpb hsa hmu hgo hsn hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo
      hmc hstk h16 hW hsp hP hCB hex (hfin hstk h16 hW hsp hP hCB hex fp N0) 0) _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.2
  · have htr : top.toNat ≤ (regs .x10).toNat := hsp ▸ hP.2.2.1
    have g := hCB.gr
    unfold Ground at g ⊢
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    exact g
  · have f := hCB.fit
    unfold Fits at f
    repeat rw [Env.next_setMem_stack (by tn)]
    exact f

end Rv64mc.Proof.Whir.VerifyWhirB
