/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyPE

  `Transcript::sumcheck_round_poly` (function 107) against its functional total contract with the error's payload
  (`FnE`): `SumcheckRoundPolyW.FnT`'s precondition and postcondition, and `ErrPay.NotOk` at the slot, so that a caller
  passing the error on returns an `Err`; and so its windowed partial contract (`specWE`, by `holds_abort_code`).

  The proof is `SumcheckRoundPolyW.kept`'s, its parts reused, with the parts that reach an `Err` return re-proved to
  carry the payload (`SumcheckRoundPolyPE.Ret`, `SumcheckRoundPolyPE.Ns`): `next_scalar`'s error (instructions 74 to
  77), `grind_check`'s result, not `-1` by the branch (128 to 130), and `next_scalars`' error, over its contract with
  the error's payload (`NsFE`, from `NextScalarsPE.specE`; 132 to 134).

  ## Main definitions

  * `PostWE`, `FnE`, `specWE`

  ## Main results

  * `keptE`, `totalE`, `ofTE`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyPE.Ns

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (PreT)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- The postcondition: `SumcheckRoundPolyW.PostW`, and the slot's payload not `Result<(), VerifierError>`'s `Ok`
    niche. -/
def PostWE (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env t claim eq regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- **`sumcheck_round_poly`'s functional total contract with the error's payload.** -/
def FnE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eq, HoldsT env p i need (PreF env t claim eq) (PostWE env t claim eq)
    (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop)

/-- **`sumcheck_round_poly`'s windowed partial contract with the error's payload**: the windowed form of `FnE`. -/
def specWE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eq, HoldsW env p i need (PreF env t claim eq) (PostWE env t claim eq)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

theorem ofTE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnE env p i need) : specWE env p i need :=
  fun t claim eq => (h t claim eq).holds_abort_code

set_option rv_sym.heap true in
/-- **`sumcheck_round_poly` returns `PostKWE`**: `SumcheckRoundPolyW.kept` with the parts reaching an `Err` return
    re-proved. -/
theorem keptE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsFE env p L.nextScalars.idx needN) (hn1 : N1F env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hes : SumF env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcF env p L.grindCheck.idx needG)
    (t : Model.TState) (claim : E) (eq : Option E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreSS env t claim eq regs m) (PostKWE env t claim eq)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩,
    hpre_21, hpre_22⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  rw [preSS] at hpre_27
  obtain ⟨hT, hS, hcl1, hcl2, hO, hOff, hnw⟩ := hpre_27
  have hn : 176 ≤ need := by omega
  have hJ := join_bW env p i L hp hL hnB hgb hpre_3 hpre_28 hpre_29 hS hpre_2
    (join_cWE env p i L hp hL hnG hgc hstop hpre_3 hpre_28 hpre_29 hS hpre_2
      (fun hr => err128WE env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr)
      (ok136WE env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hS hpre_2))
  have hE := fun hr => err132WE env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr
  have hrest := pro_okW env p i L hp (t := t) (claim := claim) (eq := eq) hpre_3 hn hpre_28 hpre_25 hpre_26
    (fun e he => by
    subst he
    exact a_nsWE env p i L hp hL hnN hns hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hE
      (a_asW env p i L hp hL hnA hnE hal hes hstop hpre_3 hpre_28 hpre_29 hS hpre_2
        (a_mulW env p i L hp hL hnM hmul hpre_3 hpre_28 hpre_29 hC hS hpre_2
          (a_catW env p i L hp hL hnC hcat hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hJ)))) (fun he => by
    subst he
    exact b_n1WE env p i L hp hL hnS hn1 hstop hpre_3 hpre_28 hpre_29 hS hpre_2
      (fun hr => err74WE env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr)
      (b_nsWE env p i L hp hL hnN hns hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hE
        (b_asW env p i L hp hL hnA hnE hal hes hstop hpre_3 hpre_28 hpre_29 hC hS hpre_2
          (b_catW env p i L hp hL hnC hcat hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hJ))))
  have hX : True → _ := fun _ => And.intro hT (And.intro hO (And.intro hOff (And.intro hnw hS)))
  clear hJ hE hT hO hOff hnw
  rv_symT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  refine hrest _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl, hcl1, hcl2, ?_, ?_⟩
  iterate 7 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · obtain ⟨-, hO, hOff, hnw, -⟩ := hX trivial
    unfold OffStack at hOff
    rw [hpre_2] at hOff
    simp only [Layouts.OptionE.byteSize] at hOff hnw
    iterate 13 refine opt_store ?_ hnw (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    exact hO
  · obtain ⟨hT, -, -, -, hS⟩ := hX trivial
    obtain ⟨hTf, -, hq, -, -⟩ := hS
    rw [hpre_2] at hTf hq
    exact TranscriptAt.frameF hT (by rv_closeT) hpre_5 (by omega) hTf hq

/-- **`Transcript::sumcheck_round_poly` computes the mirror's round polynomial, its error's payload not the `Ok`
    niche**, from `keptE` and `NextScalar.Out`'s frame, as `SumcheckRoundPolyW.total` does. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsFE env p L.nextScalars.idx needN) (hn1 : N1F env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hes : SumF env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcF env p L.grindCheck.idx needG) :
    FnE env p i need := fun t claim eq =>
  Isa.TContract.mono
    (keptE env p i L hp hL hnN hnS hnA hnE hnM hnC hnB hnG hns hn1 hal hes hmul hcat hgb hgc t claim eq)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preSS.2 hP'⟩, hal⟩, hW⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨⟨hK, hV⟩, hPS⟩, hN⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, postS.1 hPS⟩, hN⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckRoundPolyPE
