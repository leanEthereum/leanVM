/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW

  `Transcript::sumcheck_round_poly(count, claim, eq_factor)` computes the mirror's `Model.TM.sumcheckRoundPoly`
  (`FnT`): from `SumcheckRoundPolyT.PreT` and `SumcheckRoundPoly.PreS` (P4's corrected precondition: the transcript at
  `t`, the slot, the claim's limbs, the `Option<E>` anywhere apart from the stack), it ends with
  `SumcheckRoundPolyT.PostT` and `SumcheckRoundPoly.Post` (where the mirror returns the polynomial and `t'`, a fresh
  `Vec` of it in the slot and the transcript at `t'`; where it fails, `Err`), or the run ends with `a0 = 2`; and so
  its windowed partial contract (`specW`, by `holds_abort_code`).

  `SumcheckRoundPolyT`'s cuts are kept, each invariant its first conjunct: the prologue (`pro_okW`, here), the `Some`
  arm (`SumcheckRoundPolyW.ArmA`), the `None` arm (`ArmB`), the join (`Join`) and the returns (`Ret`). The callees'
  functional contracts are `next_scalar`'s, `next_scalars`' and `grind_check`'s total and partial contracts combined
  (`SumcheckRoundPolyW.Calls`), `E::sum`'s value, `E::mul`'s and `concat`'s functional total contracts.

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `PRegsW`

  ## Main results

  * `opt_some`, `opt_none`, `pro_okW`, `kept`, `total`, `ofT`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.ArmB

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs PRegs PreT PostT err74 err128 err132)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- The precondition: `SumcheckRoundPolyT.PreT` and `SumcheckRoundPoly.PreS`. -/
def PreF (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SumcheckRoundPoly.PreS env t claim eq regs m

/-- The postcondition: `SumcheckRoundPolyT.PostT` and `SumcheckRoundPoly.Post`. -/
def PostW (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SumcheckRoundPoly.Post env t claim eq regs m r' m'

/-- **`sumcheck_round_poly`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eq, HoldsT env p i need (PreF env t claim eq) (PostW env t claim eq)
    (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop)

/-- **`sumcheck_round_poly`'s windowed partial contract**: the windowed form of `FnT`, with both preconditions
    (`SumcheckRoundPolyT.PreT`, `SumcheckRoundPoly.PreS`), both posts, and `Windows`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eq, HoldsW env p i need (PreF env t claim eq) (PostW env t claim eq)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t claim eq => (h t claim eq).holds_abort_code

theorem opt_some {M : MachineState} {a : Word} {e : E} (h : OptionEAt M a (some e)) :
    M.getMem a = 1#64 ∧ M.getMem (a + 8#64) = (Model.limbs e).1 ∧ M.getMem (a + 16#64) = (Model.limbs e).2 := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, Layouts.OptionE.Some.f0, Layouts.E.c0,
    Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem opt_none {M : MachineState} {a : Word} (h : OptionEAt M a none) : M.getMem a = 0#64 := by
  simpa only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] using h

/-- What the prologue's part carries besides `PRegs`: the count's and the claim's registers as at the entry, the
    `Option<E>`, the transcript at `t`. -/
def PRegsW (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x12 = regs .x12 ∧ R .x13 = (Model.limbs claim).1 ∧ R .x14 = (Model.limbs claim).2 ∧
    OptionEAt M (regs .x15) eq ∧ TranscriptAt env M (regs .x11) t

set_option rv_sym.heap true in
/-- From the prologue's stores (instruction 14) to the first call: `next_scalars(count - 1)` (instruction 28) where
    the `Option<E>` is `Some(e)`, `next_scalar` (instruction 69) where it is `None`, with the arm's registers. -/
theorem pro_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hw : inWindow (regs .x15) 24 = true)
    (ha : (regs .x15).toNat % 8 = 0)
    (hA : ∀ e, eq = some e → ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      R .x12 = regs .x12 + 18446744073709551615#64 ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩)
    (hB : eq = none → ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (PRegs top regs R ∧ BaseM env ret top regs m M) ∧ PRegsW env t claim eq regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB0⟩, h12, h13, h14, hO, hT⟩
  have hc0 := hB0.1.2.1
  have hn0 := hB0.1.1.1
  have hs0 := hB0.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hw' := inWindow_iff.1 hw
  clear hw
  have hX := PLift.up hB0
  clear hB0
  have hY : True → _ := fun _ => And.intro hO hT
  clear hO hT
  rv_symT hp stop [54, 136] with [hlim]
  · obtain ⟨hO, hT⟩ := hY trivial
    cases eq with
    | none => exact hB rfl _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, hX.down⟩, ⟨h13, h14, h12, hc⟩, hT⟩
    | some e => exact absurd ((opt_some hO).1.symm.trans hc) (by decide)
  · obtain ⟨hO, hT⟩ := hY trivial
    cases eq with
    | none => exact absurd (opt_none hO) hc
    | some e =>
      obtain ⟨o0, o8, o16⟩ := opt_some hO
      exact hA e rfl _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, hX.down⟩, ⟨h13, h14, o8, o16,
        congrArg (· + 18446744073709551615#64) h12, o0⟩, congrArg (· + 18446744073709551615#64) h12, hT⟩

/-- `SumcheckRoundPoly.PreS`, sealed for the executor. -/
@[irreducible] def PreSS (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumcheckRoundPoly.PreS env t claim eq regs m

theorem preSS {env : Env} {t : Model.TState} {claim : E} {eq : Option E} {regs : Reg → Word} {m : MachineState} :
    PreSS env t claim eq regs m ↔ SumcheckRoundPoly.PreS env t claim eq regs m := by unfold PreSS; rfl

set_option rv_sym.heap true in
/-- **`sumcheck_round_poly` returns `PostKW`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsF env p L.nextScalars.idx needN) (hn1 : N1F env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hes : SumF env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcF env p L.grindCheck.idx needG)
    (t : Model.TState) (claim : E) (eq : Option E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreSS env t claim eq regs m) (PostKW env t claim eq)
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
    (join_cW env p i L hp hL hnG hgc hstop hpre_3 hpre_28 hpre_29 hS hpre_2
      (fun hr => err128W env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr)
      (ok136W env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hS hpre_2))
  have hE := fun hr => err132W env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr
  have hrest := pro_okW env p i L hp (t := t) (claim := claim) (eq := eq) hpre_3 hn hpre_28 hpre_25 hpre_26
    (fun e he => by
    subst he
    exact a_nsW env p i L hp hL hnN hns hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hE
      (a_asW env p i L hp hL hnA hnE hal hes hstop hpre_3 hpre_28 hpre_29 hS hpre_2
        (a_mulW env p i L hp hL hnM hmul hpre_3 hpre_28 hpre_29 hC hS hpre_2
          (a_catW env p i L hp hL hnC hcat hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hJ)))) (fun he => by
    subst he
    exact b_n1W env p i L hp hL hnS hn1 hstop hpre_3 hpre_28 hpre_29 hS hpre_2
      (fun hr => err74W env p i L hp hk hpre_3 hn hpre_28 hpre_29 hC hr)
      (b_nsW env p i L hp hL hnN hns hstop hpre_3 hpre_28 hpre_29 hS hpre_2 hE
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

/-- **`Transcript::sumcheck_round_poly` computes the mirror's round polynomial**, from `kept` and `NextScalar.Out`'s
    frame, as `SumcheckRoundPolyT.total` does. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsF env p L.nextScalars.idx needN) (hn1 : N1F env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hes : SumF env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcF env p L.grindCheck.idx needG) :
    FnT env p i need := fun t claim eq =>
  Isa.TContract.mono (kept env p i L hp hL hnN hnS hnA hnE hnM hnC hnB hnG hns hn1 hal hes hmul hcat hgb hgc t claim eq)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preSS.2 hP'⟩, hal⟩, hW⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hPS⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, postS.1 hPS⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW

/-- info: 'Rv64mc.Proof.Transcript.SumcheckRoundPolyW.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckRoundPolyW.total
