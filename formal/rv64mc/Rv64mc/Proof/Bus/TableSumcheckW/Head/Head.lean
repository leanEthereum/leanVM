/-
  Rv64mc.Proof.Bus.TableSumcheckW.Head.Head

  **The head of `table_sumcheck`'s functional proof** (instructions 29 to 203, `head_okF`): from `E29F` (after the
  prologue, the transcript at the entry's state) to `Err` with the mirror's `none`, or to `S203F` (the point and its
  weights, the claim, the transcript after `sumcheck` and the rest of the run `afterWeights`). It composes the parts
  as `TableSumcheckT.tail_ok` and `kept` do: the maximum (`max_okF`), `vec![None; n]` and `sumcheck` (`sc_okF`,
  `err_okF`), the point (`pt1_okF`, `pt2_okF`, `l2F`), the weights (`w0_okF`, `l3F`).

  `from_elem::<Option<E>>` is taken with its contract `Runtime.FromElemOptD.FnT` (`FoFnT`): its functional contract
  `FromElemOptW.FnT` and an empty vector's pointer below `NEXT`, which `sumcheck`'s functional precondition asks of
  its equalities when `n_rounds` is `0`.

  ## Main results

  * `head_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Head.W

namespace Rv64mc.Proof.Bus.TableSumcheckW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx Out)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **Instructions 29 to 203 with values**: from `E29F` to the epilogue with `Err` (the mirror's `none`), or to
    `S203F`. -/
theorem head_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO needQ needA needR needH needE needM needP : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need) (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need) (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need)
    (hfo : FoFnT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needQ)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemEW.FnT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (h203 : ∀ P N W R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E29F env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have h142 : ∀ (P N : Word) R M, S142F env a ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := fun P N =>
    w0_okF env a p i L hp hL hnE hfe hstop hstk h16 hW hC hA hx2
      (fun W R M h => l3F env a p i L hp hL hnM hnP hmul hpb hstop hstk h16 hW hC hA hx2 (h203 P N W) _ R M
        ⟨0, rfl, h⟩) (h203 P N)
  exact max_okF env a p i L hp hstk hn h16 hW hC hA hx2
    (sc_okF env a p i L hp hL hnO hnQ hfo hsc hstop hstk h16 hW hC hA hx2
      (err_okF env a p i L hp hk hstk hn h16 hW hC hx2)
      (pt1_okF env a p i L hp hL hnA hnR hnH hal hres hhe hstop hstk h16 hW hC hA hx2 fun C n =>
        pt2_okF env a p i L hp hstk hn h16 hW hC hA hx2
          (fun P R M h => l2F env a p i L hp hstk hn h16 hW hC hA hx2 (h142 P n) _ R M ⟨0, rfl, h⟩) (h142 · n)))

end Rv64mc.Proof.Bus.TableSumcheckW.Head

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.head_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.head_okF
