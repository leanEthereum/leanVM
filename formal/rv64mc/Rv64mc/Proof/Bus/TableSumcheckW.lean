/-
  Rv64mc.Proof.Bus.TableSumcheckW

  `verifier::bus::table_sumcheck` (index 54) computes the mirror's `tableSumcheckRust` (`totalF : FnTB`): from
  `TableSumcheckT.PreT`, `TableSumcheck.PreR` and the `usize` bounds (`FDefs.Bounds`), it returns `TableSumcheckT`'s
  `PostT` and the spec's two-sided `Post` (`Ok` of the mirror's rows with the transcript at its last state where the
  mirror returns, `Err` where it fails), writing at most `TableSumcheckT.Out`, or ends the run with `a0 = 2`.

  The proof composes the prologue (`Pro.pro_okF`) with the four groups of parts, joined at `FDefs`' invariants:
  `Head` (instructions 29 to 203: the maximum height, `sumcheck`, the point, the weights), `Rows` (203 to 312 and
  473 to 481: the rows), `Term` (312 to 348, 427 to 488: the zip, `checked`, the terminal loop, the check and the
  result) and `Mid` (349 to 426: a terminal pass's constraints and forms).

  ## Main results

  * `keptF`, `totalF`, `totalW`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Pro
import Rv64mc.Proof.Bus.TableSumcheckW.Head.Head
import Rv64mc.Proof.Bus.TableSumcheckW.Rows.Rows
import Rv64mc.Proof.Bus.TableSumcheckW.Term.Term
import Rv64mc.Proof.Bus.TableSumcheckW.Mid.Mid

namespace Rv64mc.Proof.Bus.TableSumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (PreT Out)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

/-- **`table_sumcheck` returns `PostKF`** at the arguments `a`: the prologue, then the parts. -/
theorem keptF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needH needE needM needP needC needN needS needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need)
    (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need) (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need) (hnD : 336 + needD ≤ need)
    (hnF : 336 + needF ≤ need)
    (hfo : Head.FoFnT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needQ)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemEW.FnT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hcf : Layout.ConstraintsW.ConstraintsF env p L.constraints.idx needT)
    (hco : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needT)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD)
    (hev : Layout.FormEvaluateWE.EvalF env p L.evaluate.idx needF) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreAS env a regs m) (PostKF env a) Out
      (Stop := AbortStop) :=
  pro_okF env a p i L hp (by omega) fun hstop hk hstk h16 hW hC hA hx2 =>
    have hterm := Term.term_okF env a p i L hp hL hnK hnS hnD hnM hnc hsf hdot hmul hstop hk hstk h16 hW hC hA hx2
      fun _ _ _ _ _ => Mid.mid_okF env a p i L hp hL hnT hnD hnA hnR hnH hnF hcf hco hdot hal hres hhe hev hstop
        hstk h16 hW hC hA hx2
    Head.head_okF env a p i L hp hL hnO hnQ hnA hnR hnH hnE hnM hnP hfo hsc hal hres hhe hfe hmul hpb hstop hk hstk
      h16 hW hC hA hx2
      (Rows.rows_okF env a p i L hp hL hdata hnA hnH hnC hnS hnP hnN hal hhe hcp hsf hpb hns hnsP hstop hk hstk
        h16 hW hC hA hx2 hterm.1 hterm.2)

/-- **`table_sumcheck` computes the mirror's `tableSumcheckRust`**, or ends the run with `a0 = 2`. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needH needE needM needP needC needN needS needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need)
    (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need) (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need) (hnD : 336 + needD ≤ need)
    (hnF : 336 + needF ≤ need)
    (hfo : Head.FoFnT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needQ)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemEW.FnT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hcf : Layout.ConstraintsW.ConstraintsF env p L.constraints.idx needT)
    (hco : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needT)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD)
    (hev : Layout.FormEvaluateWE.EvalF env p L.evaluate.idx needF) :
    FnTB env p i need :=
  fnTB_of fun a => keptF env a p i L hp hL hdata hnO hnQ hnA hnR hnH hnE hnM hnP hnC hnN hnS hnK hnT hnD hnF hfo
    hsc hal hres hhe hfe hmul hpb hcp hns hnsP hsf hnc hcf hco hdot hev

end Rv64mc.Proof.Bus.TableSumcheckW

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.totalF
