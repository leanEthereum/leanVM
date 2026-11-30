/-
  Rv64mc.Proof.Transcript.SumcheckPE

  `verifier::transcript::sumcheck` (function 85) against its functional total contract with the error's payload
  (`FnE`): `SumcheckW.FnT`'s precondition and postcondition, and `ErrPay.NotOk` at the result, so that a caller passing
  the error on returns an `Err`; and so its windowed partial contract (`specWE`, by `holds_abort_code`).

  The proof is `SumcheckW.kept`'s, its parts reused, over `sumcheck_round_poly`'s contract with the error's payload
  (`SumcheckRoundPolyPE.FnE`), with the round polynomial's part and the returns re-proved (`SumcheckPE.Parts`): the
  `Err` return (instructions 92 to 96) stores the round polynomial's payload, not the `Ok` niche by that contract.

  ## Main definitions

  * `PostWE`, `FnE`, `specWE`

  ## Main results

  * `loopWE`, `keptE`, `totalE`, `ofTE`
-/

import Rv64mc.Proof.Transcript.SumcheckPE.Parts

namespace Rv64mc.Proof.Transcript.SumcheckPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckT (Out Ctx BaseM LInv FInv PreT PostT n_small out_miss)
open Rv64mc.Proof.Transcript.SumcheckW
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- The postcondition: `SumcheckW.PostW`, and the result's payload not `Result<(), VerifierError>`'s `Ok` niche. -/
def PostWE (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env t claim eqs regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- **`sumcheck`'s functional total contract with the error's payload.** -/
def FnE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, HoldsT env p i need (PreF env t claim eqs) (PostWE env t claim eqs) Out (Stop := AbortStop)

/-- **`sumcheck`'s windowed partial contract with the error's payload**: the windowed form of `FnE`. -/
def specWE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, HoldsW env p i need (PreF env t claim eqs) (PostWE env t claim eqs) Out

theorem ofTE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnE env p i need) : specWE env p i need :=
  fun t claim eqs => (h t claim eqs).holds_abort_code

set_option rv_sym.heap true in
/-- **The loop over the rounds**, `k` left: `SumcheckW.loopW` with `rp_okWE`. -/
theorem loopWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needS needP : Nat} (hnR : 160 + needR ≤ need) (hnS : 160 + needS ≤ need)
    (hnP : 160 + needP ≤ need) (hrp : SumcheckRoundPolyPE.FnE env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ R .x22 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧
      BaseM env ret top regs m M) ∧ Run0 t claim eqs regs = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, k ≤ (regs .x16).toNat ∧ (LInv env ret top regs m ((regs .x16).toNat - k) R M ∧
      LW env t claim eqs regs ((regs .x16).toNat - k) R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => k ≤ (regs .x16).toNat ∧ (LInv env ret top regs m ((regs .x16).toNat - k) R M ∧
      LW env t claim eqs regs ((regs .x16).toNat - k) R M))
    fun k R M ⟨hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.1
  have hn0 : regs .x16 ≠ 0#64 := fun h => by
    rw [h, show (0#64 : Word).toNat = 0 from rfl] at hj
    omega
  obtain ⟨hns, hw, ha⟩ := n_small hC hn0
  exact rp_okWE env p i L hp hL hnR hrp hstop hstk h16 hW hw ha hS h2 herr
    (smp_okW env p i L hp hL hnS hsa hstop hstk h16 hW hns hS h2
      (push_okW env p i L hp hL hnP hpe hstk h16 hW hC hns hS h2 hfin fun R' M' h => ih (k - 1) R' M' (by omega)
        ⟨by omega, by rwa [show (regs .x16).toNat - (k - 1) = (regs .x16).toNat - k + 1 by omega]⟩)) R M hI

set_option rv_sym.heap true in
/-- **`sumcheck` returns `PostKWE`**: `SumcheckW.kept` with `loopWE` and the returns with the payload. -/
theorem keptE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyPE.FnE env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreSS env t claim eqs regs m) (PostKWE env t claim eqs) Out
      (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩,
    hpre_23, hpre_24, hpre_25⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25
  rw [preSS] at hpre_26
  have hS := hpre_26
  have hn : 160 ≤ need := by omega
  have hfin := fin_okWE env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC hS hpre_2
  have herr := err_okWE env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC
  have hlp := loopWE env p i L hp hL hnR hnS hnP hrp hsa hpe hstop hpre_3 hpre_27 hpre_28 hC hS hpre_2 hfin herr
  have hent := ent_okW env p i L hp hL hnA hal hstop hpre_3 hpre_27 hpre_28 hC hS hpre_2 hfin fun R M h =>
    hlp _ R M ⟨Nat.le_refl _, by rwa [Nat.sub_self]⟩
  have hX : True → _ := fun _ => And.intro hS.1 (And.intro hS.2.1 (And.intro hS.2.2.1 hS.2.2.2.1))
  clear hlp hfin herr hS hpre_26
  rv_symT hp stop [34] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  refine hent _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  iterate 7 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp only [MachineState.getMem_setMem_eq]
  · rfl
  · exact (hX trivial).2.2.2
  · exact (hX trivial).2.2.1
  · obtain ⟨hT, hSA, -⟩ := hX trivial
    obtain ⟨hTf, -, hq, -, -⟩ := hSA
    rw [hpre_2] at hTf hq
    exact TranscriptAt.frameF hT (by rv_closeT) hpre_5 (by omega) hTf hq

/-- **`sumcheck` computes the mirror's sumcheck, its error's payload not the `Ok` niche**, from `keptE` and `Out`'s
    frame, as `SumcheckW.total` does. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyPE.FnE env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP) :
    FnE env p i need := fun t claim eqs =>
  Isa.TContract.mono (keptE env p i L hp hL hnA hnR hnS hnP hal hrp hsa hpe t claim eqs)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preSS.2 hP'⟩, hal⟩, hW⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨⟨hK, hV⟩, hPS⟩, hN⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, postS.1 hPS⟩, hN⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckPE

/-- info: 'Rv64mc.Proof.Transcript.SumcheckPE.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckPE.totalE
