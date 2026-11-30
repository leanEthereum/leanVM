/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundQ

  The round's pushes in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template steps 222 to
  236 and 109 to 129, `VerifyWhirT.pa_ok`, `pb_ok`, `pc_ok`, `pr_ok` and `ps_ok`'s): stores and branches, no call
  (the rounds' `grow_one` is not reached). `RB` is carried across the challenge's two stores into `alphas` and the
  length's rise (one more alpha), and across the round's six stores; the ground tag is untouched by them.

  ## Main results

  * `xb_frame5`: `XB` across a frame agreeing on the headers but `alphas`' length
  * `rb_push`, `rb_six`: `RB` and the ground tag across the challenge's push and the round's
  * `pa_okB`, `pb_okB`, `pc_okB`, `pr_okB`, `ps_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundDefs
import Rv64mc.Proof.Whir.VerifyWhirT.RoundR

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (SM RdW LvM BaseM FreshV ApartV QInv PInv TInv UInv qm pm el_goals rnd_addr
  rl_goals pq base_slot base_fresh vecT_of3 succ64 dec64 x9e fr_store)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Two frame words at different offsets differ. -/
theorem fr_ne {top c d : Word} (h : c ≠ d) : top + c ≠ top + d := fun e => h (by simpa using e)

/-- **`GLen` across a memory agreeing on `glued`'s length word.** -/
theorem glen_of {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (h : GLen top regs lv M)
    (e : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64)) :
    GLen top regs lv X := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at lX lM
  unfold GLen at h ⊢
  rw [lX, e, ← lM]
  exact h

/-- **`XB` across a frame** whose `out` lies at or above the stack's limit, agreeing on `alphas`' capacity and
    pointer and on `glued`'s header (not on `alphas`' length), more alphas drawn. -/
theorem xb_frame5 {env : Env} {top fp : Word} {L N0 A A' k k' : Nat} {M X : MachineState} {sp : Word}
    {out : Word → Prop} (h : XB env top L fp N0 A k M)
    (hG : VecT env M (top + 18446744073709551320#64) 80) (hF : env.Frame sp out M X)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat)
    (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k) (hA : A ≤ A')
    (hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      X.getMem (top + c) = M.getMem (top + c)) : XB env top L fp N0 A' k' X := by
  have hf := folds_frame h hF hout
  have hg := buf_frame hG hF hout
  have hn := hF.1
  obtain ⟨-, -, cAM, pAM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cGM, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cGX, pGX, lGX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  have cA : vecCap X (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64) := by
    rw [cAX, cAM]; exact hh _ (.inl rfl)
  have pA : vecPtr X (top + 18446744073709551296#64) = vecPtr M (top + 18446744073709551296#64) := by
    rw [pAX, pAM]; exact hh _ (.inr (.inl rfl))
  have cG : vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
    rw [cGX, cGM]; exact hh _ (.inr (.inr (.inl rfl)))
  have pG : vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
    rw [pGX, pGM]; exact hh _ (.inr (.inr (.inr (.inl rfl))))
  have lG : vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) := by
    rw [lGX, lGM]; exact hh _ (.inr (.inr (.inr (.inr rfl))))
  have hgs := gsum_keep hG lG pG hg
  unfold XB at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply xb_of (by rw [hgs]; omega) ?_ (fun j hj => (hf j hj).trans (h3 j hj)) h4 (by omega)
    (by unfold FreshN at h6 ⊢; rw [cA, pA]; exact h6) (by unfold FreshN at h7 ⊢; rw [cG, pG]; exact h7)
  intro j hj
  rw [lG] at hj
  rw [pG]
  obtain ⟨-, ⟨-, -, hb', -⟩, hlc⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb'
  have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by omega
  rcases hb' with hb' | ⟨-, hb', -⟩
  · omega
  unfold Env.Live at hb'
  have hlay := env.layout
  have hnx := env.heapEnd.isLt
  have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
  refine gOk_of_words (h2 j hj) hn hA fun c hc _ => hg _ ?_ ?_
  · rw [toNat_add_ofNat (by omega), e]; omega
  · rw [toNat_add_ofNat (by omega), e]; omega

/-- **`RB` and the ground tag across the challenge's push** (steps 222 to 230): the two words stored into
    `alphas`' buffer, which has room, and its length raised; one more alpha, the budget kept. -/
theorem rb_push {env : Env} {ret top : Word} {regs : Reg → Word} {m M Z : MachineState} {fp : Word}
    {N0 lv r k : Nat} {v1 v2 w : Word}
    (hS : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat)
    (hlt : vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64))
    (hw : w = vecLen M (top + 18446744073709551296#64) + 1#64)
    (hZ : Z = ((M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2).setMem (top + 18446744073709551312#64) w)
    (h : RB env top regs fp N0 lv r k M) (hg : Ground M (regs .x10) false) (hGL : GLen top regs lv M) :
    RB env top regs fp N0 lv (r + 1) k Z ∧ Ground Z (regs .x10) false ∧ GLen top regs lv Z := by
  obtain ⟨hlen, -, -, -, -, -, -, -⟩ := pm hS hO0 hlim hnx hlt hw hZ
  obtain ⟨hXL, hal, hXB⟩ := h
  subst hZ
  set a := M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) with ha
  set X := (M.setMem a v1).setMem (a + 8#64) v2 with hXd
  have hQ := qm (X := X) hS hO0 hlim hlt rfl
  have hBX := hQ.1
  have hnX := hQ.2
  have hlay := env.layout
  obtain ⟨-, -, w128, -, -, -, hLv⟩ := hS
  have hnM := hLv.base.1.1.2.1
  obtain ⟨-, ⟨-, -, hbA, hcA⟩, hlA⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hcA
  have hlt' := BitVec.lt_def.1 hlt
  set n := (vecLen M (top + 18446744073709551296#64)).toNat with hn
  set P := vecPtr M (top + 18446744073709551296#64) with hP
  set C := (vecCap M (top + 18446744073709551296#64)).toNat with hC
  have hC0 : C ≠ 0 := by omega
  obtain ⟨-, hlive, -⟩ := hbA.resolve_left (by rw [← hC]; exact hC0)
  unfold Env.Live at hlive
  have hN0P : N0 ≤ P.toNat := by
    have hf := xb_freshA hXB
    unfold FreshN at hf
    exact hf.resolve_left fun e => hC0 (by rw [hC, e]; rfl)
  obtain ⟨hfp, hN0n⟩ := xb_n0 hXB
  have ea : a.toNat = P.toNat + 16 * n := by
    show (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)).toNat = _
    rw [hLv.aP, w128, ← hP, toNat_add_ofNat (by omega)]
  have ea8 : (a + 8#64).toNat = P.toNat + 16 * n + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), ea]
  have kX : ∀ y : Word, (y.toNat < a.toNat ∨ P.toNat + 16 * C ≤ y.toNat) → X.getMem y = M.getMem y :=
    fun y hy => by
      rw [hXd, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c) :=
    fun c h1 => by
      have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
        rw [BitVec.toNat_add]; have := c.isLt; omega
      exact kX _ (.inr (by rw [e]; omega))
  have hfold : ∀ j, j < (foldsOf (LOf regs)).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have := env.heapEnd.isLt
    have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
    exact kX _ (.inl (by rw [e]; omega))
  have hglue : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have hag := hLv.ag
  unfold ApartV Apart at hag
  rw [← hP, ← hC] at hag
  have hgX : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b := fun b h1 h2 => by
    refine kX b ?_
    rcases hag with h | h | h
    · exact absurd (by rw [hC, h]; rfl) hC0
    · rw [h] at h2; simp at h2; omega
    · omega
  have hXa : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + (r + 1)) k X :=
    xb_keep hXB hLv.g.1 (by rw [hnX]) (by rw [hnX]) (by omega) hfold
      (fun c hc => kF c (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hgX
  have hnXh : (env.next X).toNat ≤ env.heapEnd.toNat := by rw [hnX]; exact hnM
  have hF : env.Frame top Tactic.F X (X.setMem (top + 18446744073709551312#64) w) :=
    fr_store (Env.Frame.refl hnXh) (by tn) (by tn)
  have hGX : VecT env X (top + 18446744073709551320#64) 80 :=
    vecT_of3 hLv.g.1 (by rw [hnX]) (kF _ (by decide)) (kF _ (by decide)) (kF _ (by decide))
  have kS : ∀ c : Word, c ≠ 18446744073709551312#64 →
      (X.setMem (top + 18446744073709551312#64) w).getMem (top + c) = X.getMem (top + c) := fun c hc =>
    MachineState.getMem_setMem_ne (fr_ne hc)
  have nZ := (base_slot hBX hO0 hlim hnx (a := top + 18446744073709551312#64) (v := w) (by tn) (by tn)).2
  refine ⟨⟨xl_keep hXL fun c hc => ?_, ?_, xb_frame5 hXa hGX hF (fun _ h => h.elim) (by rw [nZ]) (Nat.le_refl _)
    fun c hc => kS c (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩, ?_⟩
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact (kS _ (by decide)).trans (kF _ (by decide))
  · rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨?_, glen_of hGL ((kS _ (by decide)).trans (kF _ (by decide)))⟩
    unfold Ground at hg ⊢
    rw [get_slot_hi (by decide) (by omega) htr, kX _ (.inr (by omega))]
    exact hg

/-- **`RB` and the ground tag across the round's six stores** (steps 119 to 125): the scratch word, the round's
    four words into the rounds' buffer, which has room, and the rounds' length. -/
theorem rb_six {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {fp : Word}
    {N0 lv r a k : Nat} {s v0 v1 v2 v3 x : Word} (hLv : LvM env ret top regs m lv M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (htr : top.toNat ≤ (regs .x10).toNat)
    (hr : r < (vecCap M (top + 18446744073709551344#64)).toNat) (hx : x = BitVec.ofNat 64 r)
    (hX : X = (((((M.setMem (top + 18446744073709551224#64) s).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64))
    (h : RB env top regs fp N0 lv a k M) (hg : Ground M (regs .x10) false) (hGL : GLen top regs lv M) :
    RB env top regs fp N0 lv a k X ∧ Ground X (regs .x10) false ∧ GLen top regs lv X := by
  subst hx
  have hlay := env.layout
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  obtain ⟨hXL, hal, hXB⟩ := h
  obtain ⟨e, -, -, hfr, hl, hc⟩ := rnd_addr hLv hr
  have hN0R : N0 ≤ (vecPtr M (top + 18446744073709551344#64)).toNat := by
    have hf := (xl_get hXL).2.2.2.2.1
    unfold FreshN at hf
    exact hf.resolve_left fun e0 => by rw [e0] at hr; simp at hr
  obtain ⟨hfp, hN0n⟩ := xb_n0 hXB
  generalize M.getMem (top + 18446744073709551352#64) + BitVec.ofNat 64 r <<< 5 = q at e hX
  have e8 : (q + 8#64).toNat = q.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (q + 16#64).toNat = q.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e24 : (q + 24#64).toNat = q.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e224 : (top + 18446744073709551224#64).toNat = top.toNat - 392 := by tn
  have e360 : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  obtain ⟨b0, n0⟩ := base_slot hB hO0 hlim hnx (a := top + 18446744073709551224#64) (v := s) (by tn) (by tn)
  obtain ⟨b1, n1⟩ := base_fresh b0 hO0 hlim (a := q) (v := v0) (by omega) (by rw [n0]; omega)
  obtain ⟨b2, n2⟩ := base_fresh b1 hO0 hlim (a := q + 8#64) (v := v1) (by omega) (by rw [n1, n0]; omega)
  obtain ⟨b3, n3⟩ := base_fresh b2 hO0 hlim (a := q + 16#64) (v := v2) (by omega) (by rw [n2, n1, n0]; omega)
  obtain ⟨b4, n4⟩ := base_fresh b3 hO0 hlim (a := q + 24#64) (v := v3) (by omega) (by rw [n3, n2, n1, n0]; omega)
  obtain ⟨-, n5⟩ := base_slot b4 hO0 hlim hnx (a := top + 18446744073709551360#64)
    (v := BitVec.ofNat 64 r + 1#64) (by tn) (by tn)
  have hnX : env.next X = env.next M := by rw [hX]; exact n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0))))
  have kZ : ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 32 ≤ y.toNat) → y ≠ top + 18446744073709551224#64 →
      y ≠ top + 18446744073709551360#64 → X.getMem y = M.getMem y := fun y hy h1 h2 => by
    rw [hX, MachineState.getMem_setMem_ne h2,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne h1]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551224 →
      c.toNat ≠ 18446744073709551360 → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e' : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kZ _ (.inr (by rw [e']; omega)) (Tactic.ne_of_toNat (by rw [e', e224]; omega))
      (Tactic.ne_of_toNat (by rw [e', e360]; omega))
  have hfold : ∀ j, j < (foldsOf (LOf regs)).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have := env.heapEnd.isLt
    have e' : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
    exact kZ _ (.inl (by rw [e']; omega)) (Tactic.ne_of_toNat (by rw [e', e224]; omega))
      (Tactic.ne_of_toNat (by rw [e', e360]; omega))
  have hglue : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have hrg := hLv.rg
  unfold ApartV Apart at hrg
  have hgX : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b := fun b h1 h2 => by
    have hb : b.toNat < (env.next M).toNat := by
      rcases hglue with h | h
      · rw [h] at h2; simp at h2; omega
      · omega
    refine kZ b ?_ (Tactic.ne_of_toNat (by rw [e224]; omega)) (Tactic.ne_of_toNat (by rw [e360]; omega))
    rcases hrg with h | h | h
    · rw [h] at hr; simp at hr
    · rw [h] at h2; simp at h2; omega
    · omega
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lX lM
  refine ⟨⟨xl_keep hXL fun c hc => ?_, ?_, xb_keep hXB hLv.g.1 (by rw [hnX]) (by rw [hnX]) (Nat.le_refl _) hfold
    (fun c hc => ?_) hgX⟩, ?_⟩
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  · rw [lX, kF _ (by decide) (by decide) (by decide), ← lM]; exact hal
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  · refine ⟨?_, glen_of hGL (kF _ (by decide) (by decide) (by decide))⟩
    unfold Ground at hg ⊢
    rw [kZ _ (.inr (by omega)) (Tactic.ne_of_toNat (by rw [e224]; omega))
      (Tactic.ne_of_toNat (by rw [e360]; omega))]
    exact hg

set_option rv_sym.heap true in
/-- **The challenge's two words stored with no abort** (steps 222 to 226) at `ptr + 16 len` of `alphas`, which has
    room. -/
theorem pa_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R X, QInvB env ret top regs m fp N0 lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, GInvB env ret top regs m fp N0 lv r R M ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h27, hS, hRB, hg, hGL⟩, hlt⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hX := PLift.up (And.intro hS (And.intro h27 (And.intro hlt (And.intro hRB (And.intro hg hGL)))))
  clear hS h27 hlt hRB hg hGL
  rv_symT hp stop [454] with [hstk]
  all_goals
    obtain ⟨hS, h27, hlt, hRB, hg, hGL⟩ := hX.down
    have E := VerifyWhirT.el_goals hS hW hlt
  rotate_right
  · gen_mem
    exact hok _ _ ⟨M, _, _, rfl, h27, hS.2.2.1, hlt, hS, hRB, hg, hGL, hXe.symm⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2

set_option rv_sym.heap true in
/-- **`alphas`' length raised with no abort** (steps 227 to 230): the rounds' header loaded, `sp + 0x190 := len + 1`,
    to `PInvB`, one more alpha. -/
theorem pb_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv r : Nat}
    (hok : ∀ R M, PInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, QInvB env ret top regs m fp N0 lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, v1, v2, h2, h27, h9, hlt, hS, hRB, hg, hGL, hX⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  clear hpre
  obtain ⟨hBX, -⟩ := qm hS hO0 hstk hlt hX
  have hc0 := hBX.1.2.1
  have hn0 := hBX.1.1.1
  have hs0 := hBX.1.2.2.1
  have hnM := hBX.1.1.2.1
  clear hBX
  rv_introT h2
  have hY := PLift.up (And.intro hS (And.intro h27 (And.intro h9 (And.intro hlt (And.intro hX
    (And.intro hRB (And.intro hg hGL)))))))
  clear hS h27 h9 hlt hX hRB hg hGL
  rv_symT hp stop [462] with [hstk]
  obtain ⟨hS, h27, h9, hlt, hX, hRB, hg, hGL⟩ := hY.down
  gen_mem
  obtain ⟨hRBZ, hgZ, hGLZ⟩ := rb_push (Z := X) (v1 := v1) (v2 := v2) hS hO0 hstk (le_trans hn0 hnM) htr hlt
    (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX]) hRB hg hGL
  obtain ⟨hlen, hr, hlr, w120, hRd, hL', k1, k2⟩ := VerifyWhirT.pm (Z := X) (v1 := v1) (v2 := v2) hS hO0 hstk
    (le_trans hn0 hnM) hlt (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX])
  rw [← hX] at k1 k2
  refine hok _ _ ⟨⟨(vecLen M (top + 18446744073709551296#64)).toNat, rfl, ?_, hlen, h9, k2, k1, hr, hlr, w120,
    hRd, hL'⟩, hRBZ, hgZ, hGLZ⟩
  show R .x27 + 1#64 = _
  rw [h27]
  apply BitVec.eq_of_toNat_eq
  have := (vecLen M (top + 18446744073709551296#64)).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]

set_option rv_sym.heap true in
/-- **The rounds' room checked with no abort** (steps 231 to 236): the rounds are below their capacity, so their
    `grow_one` is not reached; to step 109 (pc 218). -/
theorem pc_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R M, TInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨n, h2, h27, hlen, h9, h23, h10, hr, hlr, w120, hRd, hLv⟩, hRB, hg, hGL⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv (And.intro hRd (And.intro hRB (And.intro hg hGL))))
  clear hLv hRd hRB hg hGL
  rv_symT hp stop [218, 466] with [hstk]
  · apply hok
    exact ⟨⟨n, rfl, h27, hlen, h9, h23.trans hlr, hr, w120, hlr, hY.down.2.1, hY.down.1⟩, hY.down.2.2.1,
      hY.down.2.2.2.1, hY.down.2.2.2.2⟩
  · exfalso
    have e2 := congrArg BitVec.toNat (h23.symm.trans (hc.trans h10))
    rw [hlr, BitVec.toNat_ofNat] at e2
    have := (vecCap M (top + 18446744073709551344#64)).isLt
    omega

set_option rv_sym.heap true in
/-- **The round's four words stored with no abort** (steps 109 to 126) at `ptr + 32 r` of the rounds, their length
    raised. -/
theorem pr_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R X, UInvB env ret top regs m fp N0 lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, TInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨n, h2, h27, hlen, h9, h23, hr, h18, hlr, hRd, hLv⟩, hRB, hg, hGL⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv (And.intro hRd (And.intro hRB (And.intro hg hGL))))
  clear hLv hRd hRB hg hGL
  rv_symT hp stop [254] with [hstk]
  all_goals have E := VerifyWhirT.rl_goals hY.down.1 hW hr h23
  rotate_right
  · gen_mem
    apply hok
    exact ⟨M, n, _, _, _, _, _, R .x23, R .x9, R .x18, rfl, h27, hlen, rfl, h9, rfl, h23, rfl, rfl, h18, hr, hlr,
      hY.down.2.1, hY.down.1, hY.down.2.2.1, hY.down.2.2.2.1, hY.down.2.2.2.2, hXe.symm⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2.1 | with_reducible exact E.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.1
      | with_reducible exact E.2.2.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.2.2

set_option rv_sym.heap true in
/-- **The round done with no abort** (steps 127 to 129): the transcript's address reloaded; to the loop's head with
    `RInvB (r + 1)` (the budget `rk r`), or past the loop with `AInvB` when the rounds are full (`r + 1 = F`, no round
    left in the budget). -/
theorem ps_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv r : Nat}
    (hrl : ∀ R M, RInvB env ret top regs m fp N0 lv (r + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, UInvB env ret top regs m fp N0 lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, n, a, v0, v1, v2, v3, x, k9, k18, h2, h27, hlen, h9, hk9, h13, hx, h22, h18, hk18, hr, hlr, hRd,
    hLv, hRB, hg, hGL, hX⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  clear hpre
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hLv.base.1.1.1 hLv.base.1.1.2.1
  have hcF : (vecCap M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := (xl_get hRB.1).2.2.2.1
  obtain ⟨hRBX, hgX, hGLX⟩ := rb_six hLv hO0 hstk hnx htr hr hx hX hRB hg hGL
  obtain ⟨lR, cR, pR, lA, hRdX, hLvX⟩ := VerifyWhirT.pq hLv hRd hO0 hstk hnx hr hx hX
  obtain ⟨-, e13, -, -, -, hc32⟩ := VerifyWhirT.rnd_addr hLv hr
  have hC := (vecCap M (top + 18446744073709551344#64)).isLt
  have e : (R .x18).toNat = (vecCap M (top + 18446744073709551344#64)).toNat - r - 1 := by
    rw [h18, hk18, VerifyWhirT.dec64 hr hC]
  have hx8 := hLvX.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hLvX.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB hLv hRd hX hRB hg hGL
  rv_introT h2
  have hY := PLift.up (And.intro hLvX (And.intro hRdX (And.intro hRBX (And.intro hgX hGLX))))
  clear hLvX hRdX hRBX hgX hGLX
  rv_symT hp stop [260, 482] with [hstk]
  · obtain ⟨hXL', hal', hXB'⟩ := hY.down.2.2.1
    have hF : FOf (LOf regs) lv = r + 1 := by
      have e' := e
      rw [hc] at e'
      simp only [BitVec.toNat_ofNat] at e'
      omega
    have hk : rk regs m lv r = restOf regs m lv := by
      show (FOf (LOf regs) lv - (r + 1)) * rcN (LOf regs) + restOf regs m lv = _
      rw [hF, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    apply haf
    refine ⟨⟨rfl, rfl, h27.trans (lA.trans hlen).symm, h13.trans (e13.trans pR.symm),
      by rw [h22, hx, lR]; exact VerifyWhirT.succ64 r, ?_, hY.down.2.1, hY.down.1⟩, hXL', hY.down.2.2.2.1,
      by rw [hal', hF], ?_, hY.down.2.2.2.2⟩
    · rw [lR, cR]
      rw [hc] at e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat] at e
      omega
    · rw [hF]
      rw [hk] at hXB'
      exact hXB'
  · obtain ⟨hXL', hal', hXB'⟩ := hY.down.2.2.1
    apply hrl
    have hne : (R .x18).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    refine ⟨⟨rfl, hx8, rfl, h27.trans (lA.trans hlen).symm, by rw [h9, hk9, lA, hlen]; exact VerifyWhirT.x9e n,
      by rw [cR]; omega, ?_, lR, hY.down.2.1, hY.down.1⟩, hXL', hY.down.2.2.2.1, hal', hXB',
      hY.down.2.2.2.2⟩
    rw [cR]
    apply BitVec.eq_of_toNat_eq
    show (R .x18).toNat = _
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end Rv64mc.Proof.Whir.VerifyWhirB
