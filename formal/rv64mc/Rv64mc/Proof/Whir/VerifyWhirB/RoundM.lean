/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundM

  The round's challenge, products and push room in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort
  proof (template steps 164 to 221, `VerifyWhirT.mul_ok`'s and `VerifyWhirT.ga_ok`'s). The two samples (`SaW`) leave
  no ground challenge waiting and, with the four `E::mul`s (`RingCoefficientsB.MulW`), allocate nothing, so `RB` keeps
  its budget (`rb_slot` across the scratch spills). When `alphas` is full, `grow_one` (`GoW`) runs at a capacity of
  `A0 + r`, below `log_n - 2` (`pre_le`, `sum_le`), so within `gaN`; its new buffer lies above `N0`, and `XB` is
  rebuilt there from the old one's parts. Either way the budget drops by `gaN`.

  ## Main definitions

  * `SaW`, `GoW`

  ## Main results

  * `rb_slot`, `mul_okB`, `pre_le`, `sum_le`, `ga_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundN
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Whir.RingCoefficientsB.Parts
import Rv64mc.Proof.Runtime.GrowOneB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (SInv SM sm_sample sm_none sm_slot sm_grow fr_store)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `Sponge::sample` with no abort and its heap use (`BoolB1c.sampleW`'s form). -/
def SaW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Sample.Out

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`RB` across a store** into the scratch words `[top - 440, top - 416)`. -/
theorem rb_slot {env : Env} {top fp b v : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 440 ≤ b.toNat) (hhi : b.toNat + 424 ≤ top.toNat) :
    RB env top regs fp N0 lv a k (M.setMem b v) := by
  have hb : b.toNat < top.toNat - 320 := by omega
  have hs : env.stackLimit.toNat ≤ b.toNat := by omega
  refine rb_frame h hG (fr_store (top := top) (Env.Frame.refl hnx) hs (by omega)) (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack hs]) (by omega) fun c _ _ h3 => ?_
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 ⟨e ▸ hlo, e ▸ hb⟩)

set_option rv_sym.heap true in
/-- **The challenge and the round's products with no abort** (steps 164 to 212): from `SInvB` to `MInvB`. -/
theorem mul_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 704 + needS ≤ need) (hnM : 704 + needM ≤ need)
    (hsa : SaW env p L.sample.idx needS) (hmu : RingCoefficientsB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R M, MInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hS⟩, hRB, hGL⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hS (And.intro hRB hGL))
  clear hS hRB hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [426] with [hL, hlim] using [hsa, hmu]
  obtain ⟨hS, hRB, hGL⟩ := hX.down
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 704 ≤ top.toNat := by omega
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have S1 := sm_sample hS hO0 hlim htr hro hret1_14 hret1_22 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_1 keep1_2
  have S2 := sm_sample S1 hO0 hlim htr hro hret2_14 hret2_22 hret2_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret2_16, hret2_17, hret2_18, hret2_19⟩ keep2_1 keep2_2
  have S2a := sm_slot S2 hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551192#64) (v := R .x25)
  have S3 := sm_none S2a hO0 hlim htr hro hret3_14 hret3_19 hret3_15 keep3_1
  have S3a := sm_slot S3 hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551184#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).1)
  have S3b := sm_slot S3a hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551176#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).2)
  have S4 := sm_none S3b hO0 hlim htr hro hret4_14 hret4_19 hret4_15 keep4_1
  have S5 := sm_none S4 hO0 hlim htr hro hret5_14 hret5_19 hret5_15 keep5_1
  have S6 := sm_none S5 hO0 hlim htr hro hret6_14 hret6_19 hret6_15 keep6_1
  have nx : ∀ {X : MachineState}, SM env ret top regs m lv r X → (env.next X).toNat ≤ env.heapEnd.toNat :=
    fun h => h.2.2.2.2.2.2.base.1.1.2.1
  have hle7 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    Tactic.le_of_toNat (by rw [e704]; exact h)
  have hle : ∀ a : Word, top.toNat ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    hle7 a ((Nat.sub_le _ _).trans h)
  have hk7 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    hle7 a ((Nat.sub_le_sub_left (by decide) _).trans h)
  obtain ⟨K, hK⟩ : ∃ K, rk regs m lv r + gaN (LOf regs) = K := ⟨_, rfl⟩
  rw [hK] at hRB
  have R1 := rb_frame (k' := K) hRB hS.2.2.2.2.2.2.g.1 hret1_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by omega) htop fun a h1 _ _ => keep1_1 a (hk7 a h1) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2 := rb_frame (k' := K) R1 S1.2.2.2.2.2.2.g.1 hret2_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by omega) htop fun a h1 _ _ => keep2_1 a (hk7 a h1) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2a := rb_slot R2 S2.2.2.2.2.2.2.g.1 hlim (nx S2) (b := top + 18446744073709551192#64) (v := R .x25)
    (by tn) (by tn)
  have R3 := rb_frame (k' := K) R2a S2a.2.2.2.2.2.2.g.1 hret3_14 (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack (by tn)]; omega) htop fun a h1 _ _ => keep3_1 a
      (hk7 a h1)
  have R3a := rb_slot R3 S3.2.2.2.2.2.2.g.1 hlim (nx S3) (b := top + 18446744073709551184#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).1) (by tn) (by tn)
  have R3b := rb_slot R3a S3a.2.2.2.2.2.2.g.1 hlim (nx S3a) (b := top + 18446744073709551176#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).2) (by tn) (by tn)
  have R4 := rb_frame (k' := K) R3b S3b.2.2.2.2.2.2.g.1 hret4_14 (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn)]; omega) htop fun a h1 _ _ => keep4_1 a
      (hk7 a h1)
  have R5 := rb_frame (k' := K) R4 S4.2.2.2.2.2.2.g.1 hret5_14 (fun _ h => h.elim) (by omega) htop fun a h1 _ _ =>
    keep5_1 a (hk7 a h1)
  have R6 := rb_frame (k' := K) R5 S5.2.2.2.2.2.2.g.1 hret6_14 (fun _ h => h.elim) (by omega) htop fun a h1 _ _ =>
    keep6_1 a (hk7 a h1)
  refine hok _ _ ⟨rfl, S6, hK ▸ R6, ?_, ?_⟩
  · unfold Ground
    rw [keep6_1 _ (hle _ htr), keep5_1 _ (hle _ htr), keep4_1 _ (hle _ htr),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), keep3_1 _ (hle _ htr),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    exact hret2_20
  · have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    have h336 := hk7 _ (by rw [e336]; omega)
    unfold GLen at hGL ⊢
    simp only [vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hGL ⊢
    rw [keep6_1 _ h336, keep5_1 _ h336, keep4_1 _ h336,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)), keep3_1 _ h336,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)),
      keep2_1 _ h336 fun ho => by
        simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange, e336] at ho; omega,
      keep1_1 _ h336 fun ho => by
        simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange, e336] at ho; omega]
    exact hGL

/-- The folds up to level `lv`'s inclusive are at most all the folds. -/
theorem pre_le (L lv : Nat) (h : lv < (foldsOf L).length) : aOf L lv + FOf L lv ≤ (foldsOf L).sum := by
  show ((foldsOf L).take lv).sum + FOf L lv ≤ _
  conv_rhs => rw [← List.take_append_drop lv (foldsOf L)]
  rw [List.sum_append, List.drop_eq_getElem_cons h, List.sum_cons,
    show FOf L lv = (foldsOf L)[lv] from by simp [FOf, h]]
  omega

/-- Where `whir_queries` answers, the folds leave at least two variables, and `log_n` is at most `30`. -/
theorem sum_le {env : Env} {L r : Nat} {qp ql : Word} (h : DeriveConfigT.QueriesOk env L r qp ql) :
    (foldsOf L).sum + 2 ≤ L ∧ L ≤ 30 := by
  obtain ⟨qs, hq, -, -⟩ := h
  obtain ⟨-, -, h2, -, -, -, h30, -⟩ := DeriveConfigW.shape (DeriveConfigW.of_queries hq).1
  have h2' : 2 ≤ L - (foldsOf L).sum := h2
  omega

/-- `RawVec<E>::grow_one` with no abort and its heap use (`BoolB1a2.growOneEW`'s form). -/
def GoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.GrowOneB.GrowOnePreB env Layouts.E.byteAlign Layouts.E.byteSize)
    (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.E.byteSize regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowOneB.growOneBudget Layouts.E.byteSize regs m)
    GrowOut

set_option rv_sym.heap true in
/-- **`alphas` made room for with no abort** (steps 213 to 221): `grow_one` when full, within `gaN`; then step 222
    with `GInvB` and `alphas` below its capacity. -/
theorem ga_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need)
    (hgo : GoW env p L.rawVecE_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R M, GInvB env ret top regs m fp N0 lv r R M ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hS, hRB, hg, hGL⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre hB
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hS (And.intro hRB (And.intro hg hGL)))
  clear hS hRB hg hGL
  rv_symT hp stop [444] with [hL, hlim] using [hgo]
  all_goals
    obtain ⟨hS, hRB, hg, hGL⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    obtain ⟨-, ⟨-, -, hb, hb'⟩, hl⟩ := hS.2.2.2.2.2.2.aV
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    simp only [BitVec.reduceAdd] at lM
    have w130 := hS.2.2.2.2.1
    have htop : 704 ≤ top.toNat := by omega
    have hfit := xb_fit hRB.2.2
  · refine hok _ _ ⟨⟨rfl, w130, hS, rb_keep hRB hS.2.2.2.2.2.2.g.1 (Nat.le_refl _)
      (Nat.add_le_add_left (Nat.le_add_right _ _) _) htop (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl),
      hg, hGL⟩, ?_⟩
    rw [w130] at hc
    have := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [cM] at hl ⊢
    rw [BitVec.lt_def]; exact Nat.lt_of_le_of_ne hl this
  all_goals
    obtain ⟨eC, eP, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    simp only [BitVec.reduceAdd] at eP
    have e296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
    have e304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
    obtain ⟨-, -, hlvL, hcR, -, -, -⟩ := xl_get hRB.1
    have hrF : r < FOf (LOf regs) lv := hcR ▸ hS.1
    have hpre := pre_le (LOf regs) lv hlvL
    have hsum : (foldsOf (LOf regs)).sum + 2 ≤ LOf regs ∧ LOf regs ≤ 30 := sum_le hS.2.2.2.2.2.2.w.2.2.2.2.2.2.2.1
    have hcap : (M.getMem (rvCapAt (top + 18446744073709551296#64))).toNat = aOf (LOf regs) lv + r := by
      rw [eC, ← hc, w130]; exact hRB.2.1
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  all_goals try rw [show Layouts.E.byteSize = 16 from rfl]
  · exact hb.imp id fun ⟨_, h, _⟩ => h
  · exact hb'
  · exact hb
  · exact hb'
  · omega
  · refine le_trans (Nat.add_le_add_left ((grow_le (L := LOf regs)).1 ?_) _)
      ((Nat.add_le_add_left (Nat.le_add_left _ _) _).trans hfit)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    omega
  · have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have e168 : (top + 18446744073709551168#64).toNat = top.toNat - 448 := by tn
    have hk1 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 320 →
        a.toNat ≠ top.toNat - 312 → m1.getMem a = M.getMem a := fun a h1 h2 h3 =>
        keep1_1 a (Tactic.le_of_toNat (by rw [e704]; exact h1)) fun ha => by
          simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
          rcases ha with rfl | rfl
          · exact h2 (by rw [eC, e296])
          · exact h3 (by rw [eP, e304])
    have hF1 : env.Frame top Tactic.F M m1 := Env.Frame.trans (Env.Frame.refl hnM) hret1_14 (by tn) fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      left
      rcases ha with rfl | rfl
      · rw [eC, e296]; omega
      · rw [eP, e304]; omega
    obtain ⟨S', hlt, kl⟩ := sm_grow hS hO0 hlim htr hro hnx hret1_14 hret1_25 hret1_15 (fun a ha => by
      simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha) hret1_16 hret1_17
      ⟨hret1_19, hret1_20, hret1_21, hret1_22⟩ keep1_1 (by rw [← w130, cM]; exact hc)
    have hb24 := le_trans hret1_24 (Nat.add_le_add_left ((grow_le (L := LOf regs)).1 (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)) _)
    clear hret1_24
    set Y := m1.setMem (top + 18446744073709551168#64) (m1.getMem (top + 18446744073709551304#64)) with hY
    have hFY : env.Frame top Tactic.F M Y := fr_store hF1 (by tn) (by tn)
    have hnY : env.next Y = env.next m1 := Env.next_setMem_stack (by tn)
    have kY : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 320 →
        a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 448 → Y.getMem a = M.getMem a :=
        fun a h1 h2 h3 h4 => by
          rw [hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; exact h4))]
          exact hk1 a h1 h2 h3
    have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551296 →
        c.toNat ≠ 18446744073709551304 → c.toNat ≠ 18446744073709551168 →
        Y.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 h2 h3 h4 => by
        have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
          rw [BitVec.toNat_add]; have := c.isLt; omega
        exact kY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
    obtain ⟨-, -, cGY, pGY, lGY⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
    obtain ⟨-, -, cGM, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    obtain ⟨-, -, -, pAY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
    simp only [BitVec.reduceAdd] at pGY lGY pGM lGM pAY
    have gc : vecCap Y (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
      rw [cGY, cGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have gp : vecPtr Y (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
      rw [pGY, pGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have gl : vecLen Y (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) := by
      rw [lGY, lGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have ap : vecPtr Y (top + 18446744073709551296#64) = m1.getMem (rvPtrAt (top + 18446744073709551296#64)) := by
      rw [pAY, hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168, e304]; omega)), eP]
    have hgb := buf_frame hS.2.2.2.2.2.2.g.1 hFY fun _ h => h.elim
    have hXY : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + r) (rk regs m lv r) Y := by
      have hXB := hRB.2.2
      refine xb_of ?_ (fun j hj => ?_) (fun j hj => (folds_frame hXB hFY (fun _ h => h.elim) j hj).trans
        (xb_folds hXB j hj)) (xb_n0 hXB).1 ((xb_n0 hXB).2.trans hFY.1) (.inr ?_) ?_
      · have hfg := xb_fitG hXB
        rw [hnY, gsum_keep hS.2.2.2.2.2.2.g.1 gl gp hgb]
        generalize rk regs m lv r = K at hfit hfg ⊢
        generalize gSum M _ _ = Gs at hfg ⊢
        omega
      · rw [gl] at hj
        rw [gp]
        obtain ⟨-, ⟨-, -, hb2, -⟩, hlc⟩ := hS.2.2.2.2.2.2.g.1
        rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
        have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by omega
        rcases hb2 with hb2 | ⟨-, hb2, -⟩
        · omega
        unfold Env.Live at hb2
        have hnx' := env.heapEnd.isLt
        have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
            (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
        refine gOk_of_words (xb_gok hXB j hj) hFY.1 (Nat.le_refl _) fun c hc _ => hgb _ ?_ ?_
        · rw [toNat_add_ofNat (by omega), e]; omega
        · rw [toNat_add_ofNat (by omega), e]; omega
      · rw [ap]; have := hret1_17.1; have := (xb_n0 hXB).2; omega
      · have := xb_freshG hXB
        unfold FreshN at this ⊢
        rw [gc, gp]; exact this
    refine hok _ _ ⟨⟨rfl, by rw [kl]; exact w130, S', ⟨xl_keep hRB.1 fun c hc => ?_, by rw [kl]; exact hRB.2.1,
      hXY⟩, ?_, by unfold GLen; rw [gl]; exact hGL⟩, hlt⟩
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)
    · unfold Ground
      rw [hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; omega)),
        hk1 _ (by omega) (by omega) (by omega)]
      exact hg

end Rv64mc.Proof.Whir.VerifyWhirB
