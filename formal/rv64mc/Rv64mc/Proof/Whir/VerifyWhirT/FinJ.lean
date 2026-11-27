/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinJ

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7b: the checked query loop of the final level
  (`Total.loop` with the queries left as the measure, `fqloop`), and parts 7a and 7b composed (`fin7ab`): from `BInv`
  at the final level (pc 1298) past the loop (`CInv`, pc 1514), to the exit or an abort.

  ## Main results

  * `fqloop`, `fin7ab`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinI

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The checked query loop** (head pc 1444): `Total.loop` over the queries left. -/
theorem fqloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL needF needA needV : Nat} (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need)
    (hnA : 704 + needA ≤ need) (hnV : 704 + needV ≤ need)
    (hlo : LanesOfT.specT env p L.closure0.idx needL) (hfr : FoldRowT.specT env p L.foldRow.idx needF)
    (hat : SubspaceAtT.specT env p L.«at».idx needA) (hne : NovelEvalT.specT env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M n k, FQInv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, M⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => ∃ k, FQInv env ret top regs m lv n k R M)
    fun n R M ⟨k, hI⟩ ih => by
      have hn := hI.2.2.2.1
      exact f6_ok env p i L hp hL hnL hlo hstop hstk h16 hW hre hpre hpast
        (fun R1 M1 N h1 => f7_ok (N := N) env p i L hp hL hnF hfr hstop hstk h16 hW hre hpre
          (f8_ok env p i L hp hL hnA hat hstop hstk h16 hW hre hpre
            (f9_ok env p i L hp hL hnV hne hstop hstk h16 hW hre hpre hexit
              (fun R' M' h' => ih (n - 1) R' M' (by omega) ⟨k - 1, h'⟩) hpast)) R1 M1 h1) R M hI
  exact fun R M n k h => key n R M ⟨k, h⟩

/-- **Parts 7a and 7b**: the final level from `BInv` (pc 1298) past the checked query loop (`CInv`, pc 1514), to the
    exit (pc 1250) or an abort. -/
theorem fin7ab (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needS needP needM needL needF needA needV : Nat}
    (hnN : 704 + needN ≤ need) (hnG : 704 + needG ≤ need) (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hnM : 704 + needM ≤ need) (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need) (hnA : 704 + needA ≤ need)
    (hnV : 704 + needV ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsq : SampleQueriesT.specT env p L.sampleQueries.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmk : Transcript.MerkleT.specT env p L.merkle.idx needM)
    (hlo : LanesOfT.specT env p L.closure0.idx needL) (hfr : FoldRowT.specT env p L.foldRow.idx needF)
    (hat : SubspaceAtT.specT env p L.«at».idx needA) (hne : NovelEvalT.specT env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ :=
  fin7a env p i L hp hL hnN hnG hnS hnP hnM hns hgc hsq hpb hmk hstop hstk h16 hW hre hpre hexit
    (fqloop env p i L hp hL hnL hnF hnA hnV hlo hfr hat hne hstop hstk h16 hW hre hpre hexit hpast) hpast

end Rv64mc.Proof.Whir.VerifyWhirT
