/-
  Rv64mc.Proof.Bus.GkrW.Values

  The values' part of `verify_gkr_grand_products` with values (`GkrT.val_ok`, instructions 287 to 378): from the
  products' check passed (`GInvF`) to the values collected (`TInvF`), or an error's stores with the mirror failing
  (`XInvF`): `va_okF` then `vl_loopF`.

  ## Main results

  * `val_okF`
-/

import Rv64mc.Proof.Bus.GkrW.ValuesLoop

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.GkrT (Ctx)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **The values' part with values** (instructions 287 to 378): the second grind, the samples, each child's
    `multilinear_eval` at them, to `TInvF`, or an error's stores where the mirror fails. -/
theorem val_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needE needA needH : Nat} (hnB : 416 + needB ≤ need)
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnE : 416 + needE ≤ need) (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgbP : GrindingBits.spec env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsaP : Samples.spec env p L.samples.idx needS)
    (hse : Multilinear.ShuntEvalW.FnT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hXe : ∀ pc R M, (pc = 840 ∨ pc = 870 ∨ pc = 872) → XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hT : ∀ R M, TInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ :=
  va_okF env p i L hp hL hnB hnG hnS hnE hnA hnH hgb hgbP hgc hgcP hsa hsaP hse hal hhe hstop hstk h16 hW hC hS h2
    hXe layer fun q R M h =>
      vl_loopF env p i L hp hL hnE hse hstop hstk h16 hW hC hS h2 hXe layer q hT 2 R M ⟨0, rfl, h⟩

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.val_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.val_okF
