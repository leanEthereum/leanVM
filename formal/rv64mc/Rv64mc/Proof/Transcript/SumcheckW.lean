/-
  Rv64mc.Proof.Transcript.SumcheckW

  `verifier::transcript::sumcheck` computes the mirror's `Model.TM.sumcheck` (`FnT`): from `SumcheckT.PreT` and
  `Sumcheck.PreS` (P4's corrected precondition: the transcript at `t`, the result's slot, the claim's limbs, the
  equality factors in the heap or the static data), it ends with `SumcheckT.PostT` and `Sumcheck.Post` (where the
  mirror returns the point, the final claim and `t'`, `Ok` of a fresh `Vec` of the point and the claim's limbs in the
  result and the transcript at `t'`; where it fails, `Err`), or the run ends with `a0 = 2`; and so its windowed
  partial contract (`specW`, by `holds_abort_code`).

  `SumcheckT`'s cuts are kept, each invariant its first conjunct: the prologue (`kept`, here), the entry
  (`SumcheckW.Push.ent_okW`), the round (`SumcheckW.Parts.rp_okW`, `smp_okW`, `SumcheckW.Push.push_okW`), the returns
  (`err_okW`, `fin_okW`); the rounds by `Total.loop` (`loopW`), the run reduced one round at a time (`Rest`). The
  callees' functional contracts are `sumcheck_round_poly`'s (`SumcheckRoundPolyW.FnT`), `Sponge::sample`'s total and
  partial contracts combined (`SmF`) and `poly_eval`'s value (`PolyEvalOwnT`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `PreSS`

  ## Main results

  * `loopW`, `kept`, `total`, `ofT`
-/

import Rv64mc.Proof.Transcript.SumcheckW.Push

namespace Rv64mc.Proof.Transcript.SumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckT (Out Ctx BaseM LInv FInv PreT PostT n_small out_miss)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- The precondition: `SumcheckT.PreT` and `Sumcheck.PreS`. -/
def PreF (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ Sumcheck.PreS env t claim eqs regs m

/-- The postcondition: `SumcheckT.PostT` and `Sumcheck.Post`. -/
def PostW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Sumcheck.Post env t claim eqs regs m r' m'

/-- **`sumcheck`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, HoldsT env p i need (PreF env t claim eqs) (PostW env t claim eqs) Out (Stop := AbortStop)

/-- **`sumcheck`'s windowed partial contract**: the windowed form of `FnT`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, HoldsW env p i need (PreF env t claim eqs) (PostW env t claim eqs) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t claim eqs => (h t claim eqs).holds_abort_code

set_option rv_sym.heap true in
/-- **The loop over the rounds**, `k` left (`j = a6 - k` done). -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needS needP : Nat} (hnR : 160 + needR ≤ need) (hnS : 160 + needS ≤ need)
    (hnP : 160 + needP ≤ need) (hrp : SumcheckRoundPolyW.FnT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M) ∧
      Run0 t claim eqs regs = none → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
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
  exact rp_okW env p i L hp hL hnR hrp hstop hstk h16 hW hw ha hS h2 herr
    (smp_okW env p i L hp hL hnS hsa hstop hstk h16 hW hns hS h2
      (push_okW env p i L hp hL hnP hpe hstk h16 hW hC hns hS h2 hfin fun R' M' h => ih (k - 1) R' M' (by omega)
        ⟨by omega, by rwa [show (regs .x16).toNat - (k - 1) = (regs .x16).toNat - k + 1 by omega]⟩)) R M hI

/-- `Sumcheck.PreS`, sealed for the executor. -/
@[irreducible] def PreSS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Sumcheck.PreS env t claim eqs regs m

theorem preSS {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} : PreSS env t claim eqs regs m ↔ Sumcheck.PreS env t claim eqs regs m := by unfold PreSS; rfl

set_option rv_sym.heap true in
/-- **`sumcheck` returns `PostKW`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyW.FnT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreSS env t claim eqs regs m) (PostKW env t claim eqs) Out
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
  have hfin := fin_okW env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC hS hpre_2
  have herr := err_okW env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC
  have hlp := loopW env p i L hp hL hnR hnS hnP hrp hsa hpe hstop hpre_3 hpre_27 hpre_28 hC hS hpre_2 hfin herr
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

/-- **`sumcheck` computes the mirror's sumcheck**, from `kept` and `Out`'s frame, as `SumcheckT.total` does. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyW.FnT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmF env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP) :
    FnT env p i need := fun t claim eqs =>
  Isa.TContract.mono (kept env p i L hp hL hnA hnR hnS hnP hal hrp hsa hpe t claim eqs)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preSS.2 hP'⟩, hal⟩, hW⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hPS⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, postS.1 hPS⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckW

/-- info: 'Rv64mc.Proof.Transcript.SumcheckW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckW.total
