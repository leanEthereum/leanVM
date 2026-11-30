/-
  Rv64mc.Proof.Bus.GkrW.Loop

  The layer loop of `verify_gkr_grand_products` with values (`GkrT.lp_loop`): from the loop's head (`HInvF`, the
  point's slice live) through the head (`hd_okF`), the children (`c1_okF`, `ch_loopF`), the products (`prod_okF`),
  the values (`val_okF`) and the tail (`tl_okF`), back to the head with a smaller `layer` or to the epilogue. The
  error paths end in `err_okF`'s stores. The measure is `layer`.

  ## Main results

  * `lp_loopG`: the loop from any values' part
  * `lp_loopF`: with `val_okF`
-/

import Rv64mc.Proof.Bus.GkrW.Products
import Rv64mc.Proof.Bus.GkrW.Children
import Rv64mc.Proof.Bus.GkrW.Values

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.GkrT (Ctx)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **The layer loop with values** (instruction 81), from any values' part `hVal`: the head, the children, the
    products, the values and the tail, back to the head with a smaller `layer` or to the epilogue. The measure is
    `layer`. -/
theorem lp_loopG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC needN needA needH needR needM needK : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnK : 416 + needK ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaP : Sample.spec env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptE.FnT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hss : ShuntScalarsW.FnT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatVecEW.FnT env p L.concat.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m)
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hVal : ∀ layer, (∀ R M, TInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, GInvF env ret top regs m t layer R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ layer : Word, layer.toNat = n ∧ HInvF env ret top regs m t layer R M ∧
      env.Live M (R .x25) (16 * (R .x20).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  have hx := fun pc hpc => err_okF (Q := Q) (rest := rest) env p i L hp hstk (by omega) hW h16 hC hfin pc hpc
  refine Total.loop (I := rvIsa) _ fun n R M ⟨layer, hln, hI, hlv⟩ ih => ?_
  have hT := tl_okF env p i L hp hL hnK hcc hstop hstk h16 hW hC hE.1 hE.2 hfin layer fun R M h hl =>
    ih _ R M (hln ▸ GkrT.step_lt hI.1.2.2.2.2.2.2.1) ⟨_, rfl, h, hl⟩
  have hG := hVal layer hT
  have hD := prod_okF env p i L hp hL hnA hnH hnR hnM hnP hal hhe hrs hem hpe hstop hstk h16 hW hC hE layer
    (fun pc h => hx pc (by omega)) hG
  have hCl := ch_loopF env p i L hp hL hnN hss hstop hstk h16 hW hC hE layer hD
  exact hd_okF env p i L hp hL hnG hnS hnP hnF hnC hgc hgcP hsa hsaP hpe hfi hsc hstop hstk h16 hW hC hE layer
    (hx 860 (by omega)) (c1_okF env p i L hp hL hnN hnA hnH hss hal hhe hstop hstk h16 hW hC hE layer hD
      fun R M h => hCl 2 R M ⟨Nat.le_refl _, h⟩) R M hI hlv

/-- **The layer loop with values** (instruction 81): `lp_loopG` with the values' part `val_okF`. -/
theorem lp_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC needN needA needH needR needM needB needS' needE needK : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaP : Sample.spec env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptE.FnT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hss : ShuntScalarsW.FnT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgbP : GrindingBits.spec env p L.grindingBits.idx needB)
    (hsm : Transcript.SamplesT.specT env p L.samples.idx needS') (hsmP : Samples.spec env p L.samples.idx needS')
    (hse : Multilinear.ShuntEvalW.FnT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : Runtime.ConcatVecEW.FnT env p L.concat.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m)
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ layer : Word, layer.toNat = n ∧ HInvF env ret top regs m t layer R M ∧
      env.Live M (R .x25) (16 * (R .x20).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ :=
  lp_loopG env p i L hp hL hnG hnS hnP hnF hnC hnN hnA hnH hnR hnM hnK hgc hgcP hsa hsaP hpe hfi hsc hss hal hhe hrs
    hem hcc hstop hstk h16 hW hC hE hfin fun layer hT =>
    val_okF env p i L hp hL hnB hnG hnS' hnE hnA hnH hgb hgbP hgc hgcP hsm hsmP hse hal hhe hstop hstk h16 hW hC hE.1
      hE.2 (fun pc R M hpc => err_okF env p i L hp hstk (by omega) hW h16 hC hfin pc (by omega) R M) layer hT

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.lp_loopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.lp_loopF

