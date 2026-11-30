/-
  Rv64mc.Proof.Bus.TableSumcheckW.Mid.Mid

  **A terminal pass's middle with values** (instructions 349 to 426, `MidOkF`): the constraints and their `dot`
  (`tb_okF`), the forms' values' buffer (`tc_okF`), the forms' loop (`l7F`) and the buffer's reload (`x426F`),
  composed from `S349F` to `S427F`.

  ## Main results

  * `mid_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Mid.TD

namespace Rv64mc.Proof.Bus.TableSumcheckW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **A terminal pass's middle with values**: from `S349F` to `S427F`. -/
theorem mid_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needA needR needH needF : Nat} (hnC : 336 + needC ≤ need)
    (hnD : 336 + needD ≤ need) (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need)
    (hnF : 336 + needF ≤ need)
    (hcf : Layout.ConstraintsW.ConstraintsF env p L.constraints.idx needC)
    (hco : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needC)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Layout.FormEvaluateWE.EvalF env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} :
    MidOkF env a p i Q ret top rest regs m W RP n Z t := by
  intro hk
  refine tb_okF env a p i L hp hL hnC hnD hcf hco hdot hstop hstk h16 hW hC hA hx2 ?_
  exact tc_okF env a p i L hp hL hnA hnR hnH hal hres hhe hstop hstk h16 hW hC hA hx2
    (fun FP B c R M h => l7F env a p i L hp hL hnF hfe hstop hstk h16 hW hC hA hx2 (FP := FP) (B := B) (c := c)
      (x426F env a p i L hp hstk (by omega) h16 hW hC hA hx2 (hk B c)) (c - 0) R M ⟨0, rfl, h⟩)
    (fun B => hk B 0)

end Rv64mc.Proof.Bus.TableSumcheckW.Mid

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.mid_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.mid_okF
