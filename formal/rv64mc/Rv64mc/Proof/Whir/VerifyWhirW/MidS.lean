/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidS

  The query loop of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof, the twin of
  `VerifyWhirB.qloopB`: the F parts of a query (`MidI`, `MidI2`, `MidO2` to `MidO4`) composed under `Total.loop`
  with `2^64 - j` as the measure.

  ## Main results

  * `qloopF`: from the head (`QHF`) past the loop (`QEF`)
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidI2
import Rv64mc.Proof.Whir.VerifyWhirW.MidO2
import Rv64mc.Proof.Whir.VerifyWhirW.MidO4

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.VerifyWhirB (BmW AlW RsW)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The query loop with values**: from its head (`QHF`, any query) past the loop (`QEF`). -/
theorem qloopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE needB needP needX needL needH needR needF needM : Nat}
    (hnA : 704 + needA ≤ need) (hnE : 704 + needE ≤ need) (hnB : 704 + needB ≤ need) (hnP : 704 + needP ≤ need)
    (hnX : 704 + needX ≤ need) (hnL : 704 + needL ≤ need) (hnH : 704 + needH ≤ need) (hnR : 704 + needR ≤ need)
    (hnF : 704 + needF ≤ need) (hnM : 704 + needM ≤ need)
    (hat : AtF env p L.«at».idx needA) (hne : NeF env p L.novelEval.idx needE)
    (hbm : BmW env p L.baseMul.idx needB) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (her : ErF env p L.extRow.idx needX) (hal : AlW env p L.alloc.idx needL)
    (hhe : Aborts env p L.handleError.idx needH) (hres : RsW env p L.reserve.idx needR)
    (hfr : FrF env p L.foldRow.idx needF) (hmu : RingCoefficientsB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hqe : ∀ R X, QEF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩) :
    ∀ j nw wp R X, QHF env ret top regs m fp N0 lv j nw wp G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have key := Total.loop (I := rvIsa)
    (fun k R X => ∃ j nw wp, QHF env ret top regs m fp N0 lv j nw wp G cfg basis R X ∧ k = 2 ^ 64 - j)
    fun k R X ⟨j, nw, wp, hH, hk⟩ ih => by
      have hj : j < 2 ^ 64 := lt_of_lt_of_le hH.1.1.2.2.2.2.2.2.2.1 (BitVec.isLt _).le
      have hfr' := fr_okF env p i L hp hL hnF hnM hfr hmu hstk h16 hW hre hpre (X0 := X) hqe
        (fun R' X' h => ih _ R' X' (by omega) ⟨j + 1, nw, wp, h, rfl⟩)
      have hex := fun hl0 => ex_okF env p i L hp h704 h16 hW hre hpre hl0 hfr'
      have hlo := fun hl0 => lo_okF env p i L hp hL hnL hnH hal hhe hstk h16 hW hre hpre
        (hs_okF env p i L hp hL h704 h16 hW hre hpre
          (rs_okF env p i L hp hL hnR hres hstk h16 hW hre hpre
            (cp_okF env p i L hp hL h704 h16 hW hre hpre
              (cl_loopF env p i L hp h704 h16 hW hre hpre (hex hl0) _))))
      have hbm' := bm_okF env p i L hp hL hnB hnP hbm hpb hstk h16 hW hre hpre
        (fun hl => er_okF env p i L hp hL hnX her hstk h16 hW hre hpre hl hfr') hlo
      exact hd_okF env p i L hp hL h704 h16 hW hre hpre
        (at_okF env p i L hp hL hnA hat hstk h16 hW hre hpre
          (ne_okF env p i L hp hL hnE hne hstk h16 hW hre hpre hbm')) R hH
  intro j nw wp R X hH
  exact key _ R X ⟨j, nw, wp, hH, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirW
