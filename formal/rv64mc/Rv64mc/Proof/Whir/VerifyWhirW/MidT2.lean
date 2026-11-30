/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidT2

  The first glued push of the non-final level in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional
  proof (template steps 518 to 554), the twins of `VerifyWhirB.gl1_okB` and `p1_okB`: from `QEF` the claim's first
  limb is spilled, `E::mul` takes `lambda * ood_value`, `glued` grows when full (`KAF`), and the `Ood` claim
  `⟨lambda, alphas.len(), Ood(point)⟩` is written at `glued`'s end (`KBF`). Each run is its B twin's, the values
  carried by `MidT`'s lemmas.

  ## Main results

  * `gl1_okF`, `p1_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidT

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirB (QEB KAB RB XB GLen VF GgW kE kG1 rb_frame rb_mono xb_fit xl_get xl_keep len_cap
  grow_le scr_arith hi_arith xb_grown folds_frame grown_words LOf FOf aOf)
open Rv64mc.Proof.Whir.VerifyWhirT (QE KA KB KC KD KM GM km_of_qm kg_st kg_call0 kg_grow fr_store fr_toNat' KW ApartV)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- `gl1_okB`'s run with the values carried through `E::mul` and the grow.
set_option maxHeartbeats 1120000 in
set_option rv_sym.heap true in
/-- **To the first push with values** (steps 518 to 536): from `QEF` to `KAF`, `lambda * ood_value` taken, the claim's
    first limb spilled, `glued` grown when full (`mtV_grow`); the run kept. -/
theorem gl1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GgW env p L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, KAF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, QEF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h19, hQ⟩, hRB, hg, hVF, hlen⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam, b, hLC,
    v25, hdg, hod, hqs, hlam, hwt, v13, v21, hrun⟩
  have hV0 := mtV_of hLC hdg hod hqs hwt hRB.2.1 hQ.1.lv.rV hQ.1.lv.rg
  have hF := PLift.up (And.intro hV0 (And.intro hlam (And.intro v25 (And.intro v13 (And.intro v21 hrun)))))
  clear hV0 hLC hdg hod hqs hwt hlam v25 v13 v21 hrun
  obtain ⟨hK, hG⟩ := km_of_qm hQ
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hl24 := len_cap hK.2.1.2.2.2.2.2.2.2.1 (xl_get hRB.1).2.2.1
    (Nat.le_trans hlen (Nat.le_add_right _ 2))
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre hQ
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have htop : 704 ≤ top.toNat := by omega
  have hx10 := hi_arith htop htr
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro hRB (And.intro hg (And.intro hVF hlen)))))
  clear hK hG hRB hg hVF hlen
  rv_symT hp stop [1074] with [hL, hlim] using [hmu, hgo]
  all_goals
    obtain ⟨hK, hG, hRB, hg, hVF, hlen⟩ := hX.down
    have hlay := env.layout
    obtain ⟨K0, G0⟩ := kg_st (c := 18446744073709551208#64) (v := R .x25) hK hG hO0 hlim (.inr rfl)
    obtain ⟨K1, G1⟩ := kg_call0 K0 G0 hO0 hlim htr hro hret1_14 hret1_19 hret1_15 keep1_1
    have hn1 := hret1_18
    generalize hVe : (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
      (M.getMem (top + 18446744073709550984#64), M.getMem (top + 18446744073709550976#64))).1 = V at *
    have KG2 := fun v => kg_st (c := 18446744073709551192#64) (v := v) K1 G1 hO0 hlim (.inl rfl)
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kw : ∀ v : Word, ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551336#64) →
        (m1.setMem (top + 18446744073709551192#64) v).getMem (top + c) = M.getMem (top + c) := by
      rintro v c (rfl | rfl) <;>
        rw [getMem_setMem_off (by decide), keep1_1 _ (Tactic.le_of_toNat (by rw [e912]; tn)),
          getMem_setMem_off (by decide)]
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at cM lM
    have hle := hG.1.1.2.2
    rw [cM, lM] at hle
    have G2 := (KG2 V).2
    obtain ⟨⟨-, ⟨-, -, hb2, hb2'⟩, -⟩, -⟩ := G2.1
    have e1192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have e1208 : (top + 18446744073709551208#64).toNat = top.toNat - 408 := by tn
    have hY1 : env.next (m1.setMem (top + 18446744073709551192#64) V) = env.next m1 := Env.next_setMem_stack (by tn)
    set Y := m1.setMem (top + 18446744073709551192#64) V with hYd
    have kY : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 424 →
        a.toNat ≠ top.toNat - 408 → Y.getMem a = M.getMem a := fun a h1 h2 h3 => by
      rw [hYd, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1192]; exact h2)),
        keep1_1 a (Tactic.le_of_toNat (by rw [e912]; exact h1)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1208]; exact h3))]
    have hFY : env.Frame top Tactic.F M Y :=
      fr_store (Env.Frame.trans (fr_store (Env.Frame.refl hnM) (by tn) (by tn)) hret1_14 (by tn)
        fun _ h => False.elim h) (by tn) (by tn)
    have hnY : (env.next Y).toNat ≤ (env.next M).toNat := by rw [hY1]; omega
    have hRBY : RB env top regs fp N0 lv (FOf (LOf regs) lv) (kE regs m lv) Y :=
      rb_frame hRB hG.1.1 hFY (fun _ h => h.elim) (Nat.add_le_add_right hnY _) htop fun a h1 _ h3 =>
        have e := scr_arith htop h1 h3
        kY a e.1 e.2.1 e.2.2
    have hgY : Ground Y (regs .x10) false := by
      unfold Ground at hg ⊢; rw [kY _ hx10.1 hx10.2.1 hx10.2.2.1]; exact hg
    have hVFY : VF env top regs lv Y :=
      VerifyWhirB.vf_keep hVF hFY.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kY _ (by tn) (by tn) (by tn)
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    have hfit := xb_fit hRBY.2.2
    have hra : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have hHY : HeapKept env M Y := ⟨hFY.1, fun b hb => hFY.getMem_below_next hnM hb fun h => h.elim⟩
    have hfY : MtF top M Y := fun b h1 h2 => kY b h1 (fun e => h2 (by omega) (by unfold KW; omega))
      (fun e => h2 (by omega) (by unfold KW; omega))
    obtain ⟨hV0, hlam, v25, v13, v21, hrun⟩ := hF.down
    have hVY := mtV_keep hV0 hK.2.2.1 hG.1.1 hHY htop hro hra hfY fun c hc => by
      rcases hc with rfl | rfl | rfl <;> exact kY _ (by tn) (by tn) (by tn)
    have hrunY := mt_run_keep hrun ha360 htr hB.2.2.1.2.1 hHY.1 fun b hb =>
      hb.elim (hHY.2 b) fun h => kY b (by omega) (by omega) (by omega)
    have o2 := hV0.1.2.2.2.2.2.1.2.1
    have o3 := hV0.1.2.2.2.2.2.1.2.2
    rw [hlam.1, hlam.2, o2, o3, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hVe
    have w128 : Y.getMem (c1Slot top) = (Model.limbs c).1 := by
      rw [c1Slot, hYd, getMem_setMem_off (by decide), keep1_1 _ (Tactic.le_of_toNat (by rw [e912]; tn)),
        MachineState.getMem_setMem_eq]
      exact v25
  · obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
    simp only [BitVec.reduceAdd] at cX lX
    refine hok _ _ ⟨⟨⟨rfl, rfl, by rw [lX, kw _ _ (.inr rfl)]; rfl, by rw [cX, kw _ _ (.inl rfl)]; rfl, ?_,
      (KG2 _).1, G2⟩, rb_mono hRBY ?_, hgY, hVFY, ?_⟩, ?_⟩
    · rw [lX, cX, kw _ _ (.inr rfl), kw _ _ (.inl rfl)]
      exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
    · unfold kG1 kE; omega
    · unfold GLen at hlen ⊢; rw [lX, kw _ _ (.inr rfl), ← lM]; exact hlen
    · refine ⟨s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam, b, hVY, ?_, ?_, ?_, ?_, ?_, ?_, w128, hrunY⟩
      · exact v13
      · exact v21
      · exact hlam.1
      · exact hlam.2
      · rw [hYd, MachineState.getMem_setMem_eq, hVe]
      · rw [Tactic.rf_get_x24, hlam.1, hlam.2, o2, o3, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
  all_goals try rw [show Layouts.GluedClaim.byteSize = 80 from rfl]
  · exact hb2.imp id fun ⟨_, h, _⟩ => h
  · exact hb2'
  · exact hb2
  · exact hb2'
  · have hcapY : (Y.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kw _ _ (.inl rfl), ← hc, ← lM]
    rw [hcapY]; omega
  · have hcapY : (Y.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kw _ _ (.inl rfl), ← hc, ← lM]
    unfold Fits
    refine le_trans (Nat.add_le_add_left ((grow_le (L := 0)).2 ?_) _) ?_
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega
    · unfold kE at hfit; omega
  · obtain ⟨K3, G3, l3, c3⟩ := kg_grow (KG2 V).1 G2 hO0 hlim htr hro hret2_14 hret2_25 hret2_15 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
        exact ha) keep2_1 ⟨hret2_16, hret2_17, hret2_18⟩ ⟨hret2_19, hret2_20, hret2_21, hret2_22⟩
    have hcapY : (Y.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kw _ _ (.inl rfl), ← hc, ← lM]
    have e1320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
    have e1328 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := by tn
    have kM2 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 296 →
        a.toNat ≠ top.toNat - 288 → m2.getMem a = Y.getMem a := fun a h1 h2 h3 =>
      keep2_1 a (Tactic.le_of_toNat (by rw [e912]; exact h1)) fun ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
        rcases ha with rfl | rfl
        · exact h2 e1320
        · exact h3 e1328
    have hb24 := le_trans hret2_24 (Nat.add_le_add_left ((grow_le (L := 0)).2 (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)) _)
    clear hret2_24
    have hXB2 : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) (kG1 regs m lv) m2 := by
      refine xb_grown hRBY.2.2 G2.1.1 ⟨hret2_16, hret2_17, hret2_18⟩ ⟨hret2_19, hret2_20, hret2_21, hret2_22⟩
        hret2_14.2.1 c3.le hret2_14.1 ?_ (folds_frame hRBY.2.2 hret2_14 fun b hb => ?_) l3 fun c hc => ?_
      · rw [hY1]; unfold kG1 kE; omega
      · simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at hb
        rcases hb with rfl | rfl
        · rw [e1320]; omega
        · rw [e1328]; omega
      · rcases hc with rfl | rfl <;> exact kM2 _ (by tn) (by tn) (by tn)
    obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
    obtain ⟨-, -, cY, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m2
    obtain ⟨-, -, -, -, lA2⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 m2
    obtain ⟨-, -, -, -, lAY⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
    simp only [BitVec.reduceAdd] at cX lX cY lA2 lAY
    have hHK2 : HeapKept env Y m2 := ⟨hret2_14.1, fun b hb => hret2_14.getMem_below_next
      (by rw [hY1]; exact hret1_14.2.1) hb fun ho => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ho
        rcases ho with rfl | rfl
        · rw [e1320] at hb; omega
        · rw [e1328] at hb; omega⟩
    have hf2 : MtF top Y m2 := fun b h1 h2 => kM2 b h1 (fun e => h2 (by omega) (by unfold KW; omega))
      (fun e => h2 (by omega) (by unfold KW; omega))
    have hfr : (env.next Y).toNat ≤ (vecPtr m2 (top + 18446744073709551320#64)).toNat := by
      have := hret2_17.1; rwa [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq] at this
    have hV2 := mtV_grow hVY (KG2 V).1.2.2.1 G3.1.1 hHK2 htop hro hra hf2 l3 hfr fun j hj =>
      grown_words G2.1.1 ⟨hret2_16, hret2_17, hret2_18⟩ ⟨hret2_19, hret2_20, hret2_21, hret2_22⟩ hret2_14.2.1
        c3.le hj
    have hrun2 := mt_run_keep hrunY ha360 htr (KG2 V).1.1.2.2.1.2.1 hHK2.1 fun b hb =>
      hb.elim (hHK2.2 b) fun h => kM2 b (by omega) (by omega) (by omega)
    refine hok _ _ ⟨⟨⟨rfl, rfl, by rw [l3, lX, kw _ _ (.inr rfl)]; rfl, by rw [cY]; rfl, ?_, K3, G3⟩,
      ⟨xl_keep hRBY.1 fun c hc => ?_, ?_, hXB2⟩, ?_, ?_, ?_⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam,
      b, hV2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrun2⟩
    · rw [l3, lX, kw _ _ (.inr rfl), hc, ← kw _ _ (.inl rfl), ← cX]
      exact c3
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kM2 _ (by tn) (by tn) (by tn)
    · rw [lA2, kM2 _ (by tn) (by tn) (by tn), ← lAY]; exact hRBY.2.1
    · unfold Ground; rw [kM2 _ hx10.1 hx10.2.2.2.1 hx10.2.2.2.2]; exact hgY
    · exact VerifyWhirB.vf_keep hVFY hret2_14.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kM2 _ (by tn) (by tn) (by tn)
    · unfold GLen at hlen ⊢; rw [l3, lX, kw _ _ (.inr rfl), ← lM]; exact hlen
    · exact v13
    · exact v21
    · exact hlam.1
    · exact hlam.2
    · rw [kM2 _ (by tn) (by tn) (by tn), hYd, MachineState.getMem_setMem_eq, hVe]
    · rw [Tactic.rf_get_x24, hlam.1, hlam.2, o2, o3, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
    · rw [c1Slot, kM2 _ (by tn) (by tn) (by tn)]; exact w128

set_option rv_sym.heap true in
/-- **The `Ood` claim pushed with values** (steps 537 to 554): its ten words at `glued`'s end (`mt_ood_at`,
    `mtV_push`), to `KBF`; the run kept (`runAt_keep`). -/
theorem p1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, KBF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KAF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h19, h9, h26, hlt, hK, hG⟩, hRB, hgr, hVF, hlen⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov,
    qs, lam, b, hV0, v18, v21, v8, v22, w118, v24, w128, hrun⟩
  have hF := PLift.up (And.intro hV0 (And.intro v18 (And.intro v21 (And.intro v8 (And.intro v22 (And.intro w118
    (And.intro v24 (And.intro w128 hrun))))))))
  clear hV0 v18 v21 v8 v22 w118 v24 w128 hrun
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hra : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h9)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro hRB (And.intro hgr (And.intro hVF hlen)))))
  clear hK hG hRB hgr hVF hlen
  rv_symT hp stop [1110] with [hlim]
  all_goals
    obtain ⟨hK, hG, hRB, hgr, hVF, hlen⟩ := hX.down
    have hlay := env.layout
    have eg := VerifyWhirT.el_toNat hG hlt
    have W := VerifyWhirT.el_win hG hW hlt hnM eg
    obtain ⟨b1, b2, -, -, b5⟩ := VerifyWhirT.gm_buf hG hlt
    have w0 := W 0 (by omega) (by omega)
    rw [BitVec.add_zero] at w0
  · exact w0.1
  · exact w0.2
  · exact (W 8 (by omega) (by omega)).1
  · exact (W 8 (by omega) (by omega)).2
  · exact (W 16 (by omega) (by omega)).1
  · exact (W 16 (by omega) (by omega)).2
  · exact (W 24 (by omega) (by omega)).1
  · exact (W 24 (by omega) (by omega)).2
  · exact (W 56 (by omega) (by omega)).1
  · exact (W 56 (by omega) (by omega)).2
  · exact (W 64 (by omega) (by omega)).1
  · exact (W 64 (by omega) (by omega)).2
  · exact (W 72 (by omega) (by omega)).1
  · exact (W 72 (by omega) (by omega)).2
  set g := M.getMem (top + 18446744073709551328#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
    vecLen M (top + 18446744073709551320#64) <<< 4) with hg
  gen_mem
  have hb : ∀ c : Word, c.toNat ≤ 72 → (g + c).toNat < env.stackLimit.toNat := fun c hc =>
    lt_of_le_of_lt (b := g.toNat + c.toNat) (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) (by omega)
  have e992 : (top + 18446744073709550992#64).toNat = top.toNat - 624 := by tn
  have e1000 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
  have hg0 : g.toNat < env.stackLimit.toNat := by omega
  obtain ⟨K1, G1, l1, c1, p1⟩ := VerifyWhirT.push1_mem hK hG hO0 hlim hlt hg
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 16#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    hXe.symm
  obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at pM
  have e1216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by tn
  have e1336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have e8 : (g + 8#64).toNat = g.toNat + 8 := by tn
  have e16 : (g + 16#64).toNat = g.toNat + 16 := by tn
  have e24 : (g + 24#64).toNat = g.toNat + 24 := by tn
  have e56 : (g + 56#64).toNat = g.toNat + 56 := by tn
  have e64 : (g + 64#64).toNat = g.toNat + 64 := by tn
  have e72 : (g + 72#64).toNat = g.toNat + 72 := by tn
  have kX : ∀ b : Word, (b.toNat < g.toNat ∨ g.toNat + 80 ≤ b.toNat) → b.toNat ≠ top.toNat - 280 →
      X.getMem b = M.getMem b := by
    intro b hb1 hb2
    rw [← hXe, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1336]; exact hb2))]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551336 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e := fr_toNat' (top := top) h1 (by omega)
    exact kX _ (.inr (by omega)) (by omega)
  have e968 : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
  have xv : X.getMem g = 18446744073709551615#64 ∧
      X.getMem (g + 8#64) = M.getMem (top + 18446744073709550968#64) ∧
      X.getMem (g + 16#64) = M.getMem (top + 18446744073709550992#64) ∧
      X.getMem (g + 24#64) = M.getMem (top + 18446744073709551000#64) ∧
      X.getMem (g + 56#64) = R .x8 ∧ X.getMem (g + 64#64) = R .x22 ∧
      X.getMem (g + 72#64) = M.getMem (top + 18446744073709551216#64) := by
    rw [← hXe]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
  obtain ⟨x0, x8, x16, x24, x56, x64, x72⟩ := xv
  have hnX : env.next X = env.next M := kX _ (.inr (by omega)) (by omega)
  have hgg : g = vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [eg, toNat_add_ofNat (by omega)])
  obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hRB.1
  have hpre := VerifyWhirB.pre_le (LOf regs) lv hlvL
  have hsum := VerifyWhirB.sum_le hK.2.1.2.2.2.2.2.2.2.1
  have hA : (M.getMem (top + 18446744073709551216#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
    rw [hK.2.2.2.2.2.2.2.2.2]; exact hRB.2.1
  have hmu := hVF.2.2.1
  have hl1 : (vecLen X (top + 18446744073709551320#64)).toNat =
      (vecLen M (top + 18446744073709551320#64)).toNat + 1 := by
    rw [l1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hok' : VerifyWhirB.GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv) g := by
    have hsum' : (foldsOf (LOf regs)).sum + 2 ≤ LOf regs := hsum.1
    refine ⟨by rw [x72, hA], fun _ => by rw [x24, x72, hmu, hA]; unfold VerifyWhirB.muOf; omega,
      fun e => absurd x0 e⟩
  have hXB : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) (kG1 regs m lv) X := by
    rw [hgg] at hok' x0
    refine VerifyWhirB.xb_push hRB.2.2 hG.1.1 hlt (by rw [hnX]) ?_ (fun b hb' => kX b (.inl (by omega)) (by omega))
      (fun c hc => ?_) hl1 hok'
    · rw [hnX, show VerifyWhirB.gwN X _ = 0 by simp [VerifyWhirB.gwN, x0]]; omega
    · rcases hc with rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
  obtain ⟨-, -, -, -, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lAX lAM
  -- The values.
  obtain ⟨hV0, v18, v21, v8, v22, w118, v24, w128, hrun⟩ := hF.down
  have htop : 704 ≤ top.toNat := by omega
  have hkz : ∀ b : Word, b.toNat < (env.next M).toNat → ¬ InRange (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat)) 80 b → X.getMem b = M.getMem b :=
    fun b hb hin => kX b (by unfold InRange at hin; rw [← hgg] at hin; omega) (by omega)
  have hfX : MtF top M X := fun b h1 h2 => kX b (.inr (by omega)) fun e => h2 (by omega) (by unfold KW; omega)
  have hkw : ∀ b, MtW top M b → X.getMem b = M.getMem b := fun b hw => hkz b (mt_wlive hV0.1 hw) fun hin =>
    hV0.2.2.2 b hw (by unfold InRange at hin ⊢; rw [← hgg, eg] at hin; simp only [VerifyWhirW.hG]; omega)
  obtain ⟨hC, hCw⟩ := mt_ood_at (Z := X) (a := g) hV0.1 (by rw [hnX]) hkw x0 x8 x16 x24 (by rw [x56, v8])
    (by rw [x64, v22]) (by rw [x72, hK.2.2.2.2.2.2.2.2.2]; exact hV0.1.2.1.1)
  rw [hgg] at hC hCw
  have hVX := mtV_push hV0 hK.2.2.1 hG.1.1 hG.2.2 htop hro hra hlt (by rw [hnX]) hkz hfX
    (fun c hc => by rcases hc with rfl | rfl <;> exact kF _ (by decide) (by decide)) hl1 hC hCw
    fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨by
        show al.length < 2 ^ 64; rw [← hV0.1.2.1.1]; exact BitVec.isLt _, fun _ _ _ h => by cases h⟩
  have hrunX := runAt_keep hrun hB hP.down hre ht0 (by omega) (fun b hb => ?_) hnX
  refine hok _ _ ⟨⟨⟨⟨rfl, l1.symm, rfl, by rw [c1]; exact h26, by rw [p1, pM]; rfl, ?_, K1, G1⟩,
    ⟨xl_keep hRB.1 fun c hc => ?_, by rw [lAX, kF _ (by decide) (by decide), ← lAM]; exact hRB.2.1, hXB⟩, ?_,
    VerifyWhirB.vf_keep hVF (by rw [hnX]) fun c hc => ?_⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam, b,
    hVX, v18, v21, v8, v22, by rw [kF _ (by decide) (by decide)]; exact w118, v24,
    by rw [c1Slot, kF _ (by decide) (by decide)]; exact w128, hrunX⟩, by unfold GLen at hlen; omega⟩
  · show _ = X.getMem (top + 18446744073709551216#64)
    rw [← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
    rfl
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
  · unfold Ground; rw [kX _ (.inr (by omega)) (by omega)]; exact hgr
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact kF _ (by decide) (by decide)
  · rcases hb with hb | hb
    · exact kX b (.inl (by omega)) (by omega)
    · exact kX b (.inr (by omega)) (by omega)

end Rv64mc.Proof.Whir.VerifyWhirW
