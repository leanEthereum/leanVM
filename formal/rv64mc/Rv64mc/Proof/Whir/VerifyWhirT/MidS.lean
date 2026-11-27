/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidS

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b: the query loop (template steps 374 to 515, program
  counters 748 back to 748, exit 1036): `Total.loop` with `2^64 - j` as the measure, `j` the query; each iteration
  from its start's memory `X0` through the parts 6b1 to 6b6.

  ## Main results

  * `qloop`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidR

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The query loop**: from its head (`QL`) past the loop (`QE`), or an abort. -/
theorem qloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE needB needP needX needL needH needR needF needM : Nat}
    (hnA : 704 + needA ≤ need) (hnE : 704 + needE ≤ need) (hnB : 704 + needB ≤ need) (hnP : 704 + needP ≤ need)
    (hnX : 704 + needX ≤ need) (hnL : 704 + needL ≤ need) (hnH : 704 + needH ≤ need) (hnR : 704 + needR ≤ need)
    (hnF : 704 + needF ≤ need) (hnM : 704 + needM ≤ need)
    (hat : SubspaceAtT.specT env p L.«at».idx needA) (hne : NovelEvalT.specT env p L.novelEval.idx needE)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (her : ExtRowT.specT env p L.extRow.idx needX) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needL)
    (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hfr : FoldRowT.specT env p L.foldRow.idx needF) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hqe : ∀ R X, QE env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, QL env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have key := Total.loop (I := rvIsa)
    (fun k R X => ∃ j nw wp, QH env ret top regs m lv j nw wp R X ∧ k = 2 ^ 64 - j)
    fun k R X ⟨j, nw, wp, hH, hk⟩ ih => by
      have hj : j < 2 ^ 64 := lt_of_lt_of_le hH.2.2.2.2.2.2.2.1 (BitVec.isLt _).le
      have hfr' := fr_ok env p i L hp hL hnF hnM hfr hmu hstop hstk h16 hW hre hpre (X0 := X) hqe
        (fun R' X' h => ih _ R' X' (by omega) ⟨j + 1, nw, wp, h, rfl⟩)
      exact hd_ok env p i L hp hL h704 h16 hW hre hpre hqe
        (at_ok env p i L hp hL hnA hat hstop hstk h16 hW hre hpre
          (ne_ok env p i L hp hL hnE hne hstop hstk h16 hW hre hpre
            (bm_ok env p i L hp hL hnB hnP hbm hpb hstop hstk h16 hW hre hpre
              (er_ok env p i L hp hL hnX her hstop hstk h16 hW hre hpre hfr')
              (lo_ok env p i L hp hL hnL hnH hal hhe hstop hstk h16 hW hre hpre
                (hs_ok env p i L hp hL h704 h16 hW hre hpre
                  (rs_ok env p i L hp hL hnR hres hstop hstk h16 hW hre hpre
                    (cp_ok env p i L hp hL h704 h16 hW hre hpre
                      (cl_loop env p i L hp h704 h16 hW hre hpre
                        (ex_ok env p i L hp h704 h16 hW hre hpre hfr') _) hfr'))))))) R hH
  intro R X h
  obtain ⟨j, nw, wp, hH⟩ := ql_iff.1 h
  exact key _ R X ⟨j, nw, wp, hH, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirT
