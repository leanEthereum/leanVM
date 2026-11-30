/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidT3

  The second glued push and the end of the non-final level in `verify_whir::<verify_stacked_opening::{closure#1}>`'s
  functional proof (template steps 555 to 623), the twins of `VerifyWhirB.p2_okB`, `p3_okB` and `le_okB`: `lambda^2`
  and `lambda^2 * batched` taken, `glued` grown when full (`KCF`), the new claim's limbs and the `Queries` claim
  `⟨lambda^2, alphas.len(), Queries(mu, queries, powers(lambda, q))⟩` written (`KDF`), the next root copied over the
  root, and the next level's head with `VInvF (lv + 1)`, the run `mE`'s, which is the next level's by its
  definition; or the exit with `XF`, the run failing, where no level is left (`hcfg`: `derive_config`'s levels).

  ## Main results

  * `p2_okF`, `p3_okF`, `le_okF`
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

-- `p2_okB`'s run with the two products' values and the grow.
set_option maxHeartbeats 430000 in
set_option rv_sym.heap true in
/-- **Room for the second claim with values** (steps 555 to 573): `lambda^2` and `lambda^2 * batched` taken, `glued`
    grown when full, to `KCF`. -/
theorem p2_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GgW env p L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, KCF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KBF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h25, h259, h26, h20, h27, hK, hG⟩, hRB, hgr, hVF⟩, s, rate, rl, c, al, rs, sub, nb, nr, op,
    ov, qs, lam, b, hV0, v18, v21, v8, v22, w118, v24, w128, hrun⟩, hlen⟩
  have hF := PLift.up (And.intro hV0 (And.intro v18 (And.intro v21 (And.intro v8 (And.intro v22 (And.intro w118
    (And.intro v24 (And.intro w128 hrun))))))))
  clear hV0 v18 v21 v8 v22 w118 v24 w128 hrun
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hl24 := len_cap hK.2.1.2.2.2.2.2.2.2.1 (xl_get hRB.1).2.2.1 hlen
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h25 (And.intro h26 h20))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have htop : 704 ≤ top.toNat := by omega
  have hx10 := hi_arith htop htr
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro h259 (And.intro h27 (And.intro hRB (And.intro hgr
    (And.intro hVF hlen)))))))
  clear hK hG h259 h27 hRB hgr hVF hlen
  rv_symT hp stop [1148] with [hL, hlim] using [hmu, hgo]
  all_goals
    obtain ⟨hK, hG, h259, h27, hRB, hgr, hVF, hlen⟩ := hX.down
    have hlay := env.layout
    obtain ⟨K1, G1⟩ := kg_call0 hK hG hO0 hlim htr hro hret1_14 hret1_19 hret1_15 keep1_1
    obtain ⟨K2, G2⟩ := kg_call0 K1 G1 hO0 hlim htr hro hret2_14 hret2_19 hret2_15 keep2_1
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kA : ∀ a : Word, top.toNat - 704 ≤ a.toNat → m2.getMem a = M.getMem a := fun a h =>
      by rw [keep2_1 _ (Tactic.le_of_toNat (by rw [e912]; exact h)),
        keep1_1 _ (Tactic.le_of_toNat (by rw [e912]; exact h))]
    have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m2.getMem (top + c) = M.getMem (top + c) := fun c h =>
      by
        have e := fr_toNat' (top := top) h (by omega)
        exact kA _ (by omega)
    obtain ⟨p2, l2, c2⟩ := VerifyWhirT.ghdr_eq kf
    have hle := hG.1.1.2.2
    obtain ⟨⟨-, ⟨-, -, hb2, hb2'⟩, -⟩, -⟩ := G2.1
    have h9 : vecLen M (top + 18446744073709551320#64) = R .x9 + 1#64 := h25 ▸ h259
    have hn2 : (env.next m2).toNat ≤ (env.next M).toNat := by have := hret1_18; have := hret2_18; omega
    have hF2 : env.Frame (top + 18446744073709550912#64) (fun _ => False) M m2 :=
      Env.Frame.trans hret1_14 hret2_14 (Nat.le_refl _) fun _ h => h.elim
    have hRB2 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (kG1 regs m lv) m2 :=
      rb_frame hRB hG.1.1 hF2 (fun _ h => h.elim) (Nat.add_le_add_right hn2 _) htop fun a h1 _ _ =>
        kA a ((Nat.sub_le_sub_left (by decide) _).trans h1)
    have hgr2 : Ground m2 (regs .x10) false := by
      unfold Ground at hgr ⊢; rw [kA _ hx10.1]; exact hgr
    have hVF2 : VF env top regs lv m2 :=
      VerifyWhirB.vf_keep hVF hF2.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kf _ (by decide)
    have hlen2 : 2 * (vecLen m2 (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 := by
      rw [l2]; exact hlen
    obtain ⟨-, -, cM, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    have hfit := xb_fit hRB2.2.2
    -- The values across the two products.
    have hra : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have hHK : HeapKept env M m2 := ⟨hF2.1, fun b hb => hF2.getMem_below_next hnM hb fun h => h.elim⟩
    have hf2 : MtF top M m2 := fun b h1 _ => kA b h1
    obtain ⟨hV0, v18, v21, v8, v22, w118, v24, w128, hrun⟩ := hF.down
    have hV2 := mtV_keep hV0 hK.2.2.1 hG.1.1 hHK htop hro hra hf2 fun c hc => by
      rcases hc with rfl | rfl | rfl <;> exact kf _ (by decide)
    have hrun2 := mt_run_keep hrun ha360 htr hB.2.2.1.2.1 hHK.1 fun b hb =>
      hb.elim (hHK.2 b) fun h => kA b (by omega)
  · refine hok _ _ ⟨⟨⟨⟨rfl, l2.symm, h9, p2.symm, by rw [kf _ (by decide)]; exact h27, ?_, K2, G2⟩,
      rb_mono hRB2 ?_, hgr2, hVF2⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam, b, hV2, ?_, ?_, ?_, ?_,
      by rw [kf _ (by decide)]; exact w118, v24, by rw [c1Slot, kf _ (by decide)]; exact w128, hrun2⟩, hlen2⟩
    · rw [l2, c2]
      exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
    · unfold kG1 VerifyWhirB.kG2; omega
    · rw [Tactic.rf_get_x23, v8, v22]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x22, v8, v22]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x19, v8, v22, v18, v21]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x8, v8, v22, v18, v21]; simp only [Prod.mk.eta, Model.eMul_eq]
  all_goals try rw [show Layouts.GluedClaim.byteSize = 80 from rfl]
  · exact hb2.imp id fun ⟨_, h, _⟩ => h
  · exact hb2'
  · exact hb2
  · exact hb2'
  · have hcapY : (m2.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kf _ (by decide), ← cM, ← hc]
    rw [hcapY]; omega
  · have hcapY : (m2.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kf _ (by decide), ← cM, ← hc]
    refine le_trans (Nat.add_le_add_left ((grow_le (L := 0)).2 ?_) _) ?_
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega
    · unfold kG1 at hfit; omega
  · have hcapY : (m2.getMem (rvCapAt (top + 18446744073709551320#64))).toNat =
        (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [Runtime.GrowOne.rvCapAt_eq, kf _ (by decide), ← cM, ← hc]
    obtain ⟨K3, G3, l3, c3⟩ := kg_grow K2 G2 hO0 hlim htr hro hret3_14 hret3_25 hret3_15 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
      exact ha) keep3_1 ⟨hret3_16, hret3_17, hret3_18⟩ ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
    have e1320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
    have e1328 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := by tn
    have kM3 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 296 →
        a.toNat ≠ top.toNat - 288 → m3.getMem a = m2.getMem a := fun a h1 h2 h3 =>
      keep3_1 a (Tactic.le_of_toNat (by rw [e912]; exact h1)) fun ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
        rcases ha with rfl | rfl
        · exact h2 e1320
        · exact h3 e1328
    have hb24 := le_trans hret3_24 (Nat.add_le_add_left ((grow_le (L := 0)).2 (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)) _)
    clear hret3_24
    have hXB3 : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) (VerifyWhirB.kG2 regs m lv)
        m3 := by
      refine xb_grown hRB2.2.2 G2.1.1 ⟨hret3_16, hret3_17, hret3_18⟩ ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
        hret3_14.2.1 c3.le hret3_14.1 ?_ (folds_frame hRB2.2.2 hret3_14 fun b hb => ?_) l3 fun c hc => ?_
      · unfold kG1 VerifyWhirB.kG2; omega
      · simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at hb
        rcases hb with rfl | rfl
        · rw [e1320]; omega
        · rw [e1328]; omega
      · rcases hc with rfl | rfl <;> exact kM3 _ (by tn) (by tn) (by tn)
    obtain ⟨-, -, -, pY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m3
    obtain ⟨-, -, -, -, lA3⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 m3
    obtain ⟨-, -, -, -, lA2⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 m2
    simp only [BitVec.reduceAdd] at pY lA3 lA2
    have k3 : m3.getMem (top + 18446744073709551216#64) = m2.getMem (top + 18446744073709551216#64) :=
      kM3 _ (by tn) (by tn) (by tn)
    have hHK3 : HeapKept env m2 m3 := ⟨hret3_14.1, fun b hb => hret3_14.getMem_below_next hret2_14.2.1 hb fun ho => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ho
        rcases ho with rfl | rfl
        · rw [e1320] at hb; omega
        · rw [e1328] at hb; omega⟩
    have hf3 : MtF top m2 m3 := fun b h1 h2 => kM3 b h1 (fun e => h2 (by omega) (by unfold KW; omega))
      (fun e => h2 (by omega) (by unfold KW; omega))
    have hfr : (env.next m2).toNat ≤ (vecPtr m3 (top + 18446744073709551320#64)).toNat := by
      have := hret3_17.1; rwa [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq] at this
    have hV3 := mtV_grow hV2 K2.2.2.1 G3.1.1 hHK3 htop hro hra hf3 l3 hfr fun j hj =>
      grown_words G2.1.1 ⟨hret3_16, hret3_17, hret3_18⟩ ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩ hret3_14.2.1
        c3.le hj
    have hrun3 := mt_run_keep hrun2 ha360 htr K2.1.2.2.1.2.1 hHK3.1 fun b hb =>
      hb.elim (hHK3.2 b) fun h => kM3 b (by omega) (by omega) (by omega)
    refine hok _ _ ⟨⟨⟨⟨rfl, by rw [l3, l2]; rfl, h9, by rw [pY]; rfl, by rw [k3, kf _ (by decide)]; exact h27,
      ?_, K3, G3⟩, ⟨xl_keep hRB2.1 fun c hc => ?_, ?_, hXB3⟩, ?_, ?_⟩, s, rate, rl, c, al, rs, sub, nb, nr, op,
      ov, qs, lam, b, hV3, ?_, ?_, ?_, ?_, ?_, v24, ?_, hrun3⟩, by rw [l3]; exact hlen2⟩
    · rw [l3, l2, hc, ← c2]
      exact c3
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kM3 _ (by tn) (by tn) (by tn)
    · rw [lA3, kM3 _ (by tn) (by tn) (by tn), ← lA2]; exact hRB2.2.1
    · unfold Ground; rw [kM3 _ hx10.1 hx10.2.2.2.1 hx10.2.2.2.2]; exact hgr2
    · exact VerifyWhirB.vf_keep hVF2 hret3_14.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kM3 _ (by tn) (by tn) (by tn)
    · rw [Tactic.rf_get_x23, v8, v22]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x22, v8, v22]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x19, v8, v22, v18, v21]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [Tactic.rf_get_x8, v8, v22, v18, v21]; simp only [Prod.mk.eta, Model.eMul_eq]
    · rw [kM3 _ (by tn) (by tn) (by tn), kf _ (by decide)]; exact w118
    · rw [c1Slot, kM3 _ (by tn) (by tn) (by tn), kf _ (by decide)]; exact w128

-- `p3_okB`'s run with the new claim's limbs and the `Queries` claim's ten words.
set_option maxHeartbeats 1600000 in
set_option rv_sym.heap true in
/-- **The `Queries` claim pushed with values** (steps 574 to 607): the new claim
    `c + lambda * ood_value + lambda^2 * batched` (its limbs the code's `xor`s, `xor_fst`, `xor_snd`), the
    `Queries` claim's ten words at `glued`'s end (`mt_qry_at`, `mtV_push`), to `KDF`. -/
theorem p3_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, KDF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 4 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KCF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h25, h259, h20, h27, hlt, hK, hG⟩, hRB, hgr, hVF⟩, s, rate, rl, c, al, rs, sub, nb, nr, op,
    ov, qs, lam, b, hV0, v23, v22, v19, v8, w118, v24, w128, hrun⟩, hlen⟩
  have hF := PLift.up (And.intro hV0 (And.intro v23 (And.intro v22 (And.intro v19 (And.intro v8 (And.intro w118
    (And.intro v24 (And.intro w128 hrun))))))))
  clear hV0 v23 v22 v19 v8 w118 v24 w128 hrun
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
  have hR := And.intro h2 (And.intro h25 h20)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro h259 (And.intro h27 (And.intro hRB (And.intro hgr
    (And.intro hVF hlen)))))))
  clear hK hG h259 h27 hRB hgr hVF hlen
  rv_symT hp stop [1216] with [hlim]
  all_goals
    obtain ⟨hK, hG, h259, h27, hRB, hgr, hVF, hlen⟩ := hX.down
    have hlay := env.layout
    obtain ⟨b1, b2, -, -, b5⟩ := VerifyWhirT.gm_buf hG hlt
    have eg : (vecPtr M (top + 18446744073709551320#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
        vecLen M (top + 18446744073709551320#64) <<< 4)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [VerifyWhirT.shl_m, VerifyWhirT.shl_m, BitVec.ofNat_add_ofNat,
        show 2 ^ 6 * (vecLen M (top + 18446744073709551320#64)).toNat +
          2 ^ 4 * (vecLen M (top + 18446744073709551320#64)).toNat =
          80 * (vecLen M (top + 18446744073709551320#64)).toNat by omega]
      exact toNat_add_ofNat (by omega)
    have W := VerifyWhirT.el_win hG hW hlt hnM eg
    have h9 : vecLen M (top + 18446744073709551320#64) = R .x9 + 1#64 := h25 ▸ h259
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
  · exact (W 32 (by omega) (by omega)).1
  · exact (W 32 (by omega) (by omega)).2
  · exact (W 40 (by omega) (by omega)).1
  · exact (W 40 (by omega) (by omega)).2
  · exact (W 48 (by omega) (by omega)).1
  · exact (W 48 (by omega) (by omega)).2
  · exact (W 56 (by omega) (by omega)).1
  · exact (W 56 (by omega) (by omega)).2
  · exact (W 64 (by omega) (by omega)).1
  · exact (W 64 (by omega) (by omega)).2
  · exact (W 72 (by omega) (by omega)).1
  · exact (W 72 (by omega) (by omega)).2
  set g := vecPtr M (top + 18446744073709551320#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
    vecLen M (top + 18446744073709551320#64) <<< 4) with hgd
  gen_mem
  obtain ⟨K1, G1⟩ := kg_st (c := 18446744073709551208#64)
    (v := M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19)
    hK hG hO0 hlim (.inr rfl)
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cN, pN, lN⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64
    (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
  simp only [BitVec.reduceAdd] at cM pM lM cN pN lN
  have kN : ∀ c : Word, c ≠ 18446744073709551208#64 →
      (M.setMem (top + 18446744073709551208#64)
        (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19)).getMem
        (top + c) = M.getMem (top + c) := fun c hc => getMem_setMem_off hc
  have ec : vecCap (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
    rw [cN, cM, kN _ (by decide)]
  have ep : vecPtr (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
    rw [pN, pM, kN _ (by decide)]
  have el : vecLen (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) := by
    rw [lN, lM, kN _ (by decide)]
  have e936 : (top + 18446744073709550936#64).toNat = top.toNat - 680 := by tn
  have e928 : (top + 18446744073709550928#64).toNat = top.toNat - 688 := by tn
  have hb : ∀ c : Word, c.toNat ≤ 72 → (g + c).toNat < env.stackLimit.toNat := fun c hc =>
    lt_of_le_of_lt (b := g.toNat + c.toNat) (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) (by omega)
  have hg0 : g.toNat < env.stackLimit.toNat := by omega
  have K2 := VerifyWhirT.push2_mem K1 G1 hO0 hlim (by rw [el, ec]; exact hlt) (by rw [ep, el]; exact eg)
    (kN _ (by decide)).symm
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (kN _ (by decide)).symm (kN _ (by decide)).symm
    (by rw [el, h9, BitVec.add_assoc]; rfl) hXe.symm
  have e1216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by tn
  have e1208 : (top + 18446744073709551208#64).toNat = top.toNat - 408 := by tn
  have e1336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have e960 : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
  have e1488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e1496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have e1504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  have e1200 : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have e8 : (g + 8#64).toNat = g.toNat + 8 := by tn
  have e16 : (g + 16#64).toNat = g.toNat + 16 := by tn
  have e24 : (g + 24#64).toNat = g.toNat + 24 := by tn
  have e32 : (g + 32#64).toNat = g.toNat + 32 := by tn
  have e40 : (g + 40#64).toNat = g.toNat + 40 := by tn
  have e48 : (g + 48#64).toNat = g.toNat + 48 := by tn
  have e56 : (g + 56#64).toNat = g.toNat + 56 := by tn
  have e64 : (g + 64#64).toNat = g.toNat + 64 := by tn
  have e72 : (g + 72#64).toNat = g.toNat + 72 := by tn
  have kX : ∀ b : Word, (b.toNat < g.toNat ∨ g.toNat + 80 ≤ b.toNat) → b.toNat ≠ top.toNat - 280 →
      b.toNat ≠ top.toNat - 408 → X.getMem b = M.getMem b := by
    intro b hb1 hb2 hb3
    rw [← hXe, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1336]; exact hb2))]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551336 →
      c.toNat ≠ 18446744073709551208 → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e := fr_toNat' (top := top) h1 (by omega)
    exact kX _ (.inr (by omega)) (by omega) (by omega)
  have xv : X.getMem g = M.getMem (top + 18446744073709550960#64) ∧
      X.getMem (g + 8#64) = M.getMem (top + 18446744073709550936#64) ∧
      X.getMem (g + 16#64) = M.getMem (top + 18446744073709550928#64) ∧
      X.getMem (g + 24#64) = M.getMem (top + 18446744073709551488#64) ∧
      X.getMem (g + 32#64) = M.getMem (top + 18446744073709551496#64) ∧
      X.getMem (g + 40#64) = M.getMem (top + 18446744073709551504#64) ∧
      X.getMem (g + 48#64) = M.getMem (top + 18446744073709551200#64) ∧ X.getMem (g + 56#64) = R .x23 ∧
      X.getMem (g + 64#64) = R .x22 ∧ X.getMem (g + 72#64) = R .x27 ∧
      X.getMem (top + 18446744073709551208#64) =
        M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19 := by
    rw [← hXe]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
  obtain ⟨x0, x8, x16, x24, x32, x40, x48, x56, x64, x72, x128⟩ := xv
  have hnX : env.next X = env.next M := kX _ (.inr (by omega)) (by omega) (by omega)
  have hgg : g = vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [eg, toNat_add_ofNat (by omega)])
  obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hRB.1
  have hpre := VerifyWhirB.pre_le (LOf regs) lv hlvL
  have hsum := VerifyWhirB.sum_le hK.2.1.2.2.2.2.2.2.2.1
  have hsum' : (foldsOf (LOf regs)).sum + 2 ≤ LOf regs := hsum.1
  have hA : (R .x27).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
    rw [h27, hK.2.2.2.2.2.2.2.2.2]; exact hRB.2.1
  have htag : X.getMem g ≠ 18446744073709551615#64 := by rw [x0]; exact hK.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hq, hqP, -, hwP, -, -, -, hmu⟩ := hVF
  have hl1 : (vecLen X (top + 18446744073709551320#64)).toNat =
      (vecLen M (top + 18446744073709551320#64)).toNat + 1 := by
    obtain ⟨-, -, -, -, lXg⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
    simp only [BitVec.reduceAdd] at lXg
    have hlv : X.getMem (top + 18446744073709551336#64) = vecLen M (top + 18446744073709551320#64) + 1#64 := by
      rw [← hXe, MachineState.getMem_setMem_eq, h9, BitVec.add_assoc]; rfl
    rw [lXg, hlv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hok' : VerifyWhirB.GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv) g := by
    refine ⟨by rw [x72, hA], fun e => absurd e htag, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [x8, x16]; exact hqP.imp id fun h => .inl (by rw [hnX]; omega)
    · rw [x32, x40]; exact hwP.imp id fun h => .inl (by rw [hnX]; omega)
    · rw [x48, x72, hmu, hA]; unfold VerifyWhirB.muOf; omega
  have hgw : VerifyWhirB.gwN X g = GluedWeightEvaluateB.iwN (VerifyWhirB.muOf regs lv) (VerifyWhirB.qOf regs lv) := by
    simp only [VerifyWhirB.gwN, htag, ↓reduceIte, x48, x16, hmu, hq]
  have hXB : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv)
      (VerifyWhirB.remN (LOf regs) (VerifyWhirB.nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv)
        (VerifyWhirB.qsOf (LOf regs) (regs .x12).toNat)) X := by
    rw [hgg] at hok' hgw
    refine VerifyWhirB.xb_push hRB.2.2 hG.1.1 hlt (by rw [hnX]) ?_
      (fun b hb' => kX b (.inl (by omega)) (by omega) (by omega)) (fun c hc => ?_) hl1 hok'
    · rw [hnX, hgw]; unfold VerifyWhirB.kG2; omega
    · rcases hc with rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lAX lAM
  -- The values.
  obtain ⟨hV0, v23, v22, v19, v8, w118, v24, w128, hrun⟩ := hF.down
  have htop : 704 ≤ top.toNat := by omega
  have hkz : ∀ b : Word, b.toNat < (env.next M).toNat → ¬ InRange (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat)) 80 b → X.getMem b = M.getMem b :=
    fun b hb hin => kX b (by unfold InRange at hin; rw [← hgg] at hin; omega) (by omega) (by omega)
  have hfX : MtF top M X := fun b h1 h2 => kX b (.inr (by omega)) (fun e => h2 (by omega) (by unfold KW; omega))
    (fun e => h2 (by omega) (by unfold KW; omega))
  have hkw : ∀ b, MtW top M b → X.getMem b = M.getMem b := fun b hw => hkz b (mt_wlive hV0.1 hw) fun hin =>
    hV0.2.2.2 b hw (by unfold InRange at hin ⊢; rw [← hgg, eg] at hin; simp only [VerifyWhirW.hG]; omega)
  have hal := hV0.1.2.2.1
  obtain ⟨hC, hCw⟩ := mt_qry_at (Z := X) (a := g) hV0.1 (by rw [hnX]) hkw x0 x8 x16 x24 x32 x40
    (by rw [x48, hmu]; unfold VerifyWhirB.muOf; rw [hal]) (by rw [x56, v23]) (by rw [x64, v22])
    (by rw [x72, h27, hK.2.2.2.2.2.2.2.2.2]; exact hV0.1.2.1.1)
  rw [hgg] at hC hCw
  have hVX := mtV_push hV0 hK.2.2.1 hG.1.1 hG.2.2 htop hro hra hlt (by rw [hnX]) hkz hfX
    (fun c hc => by rcases hc with rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)) hl1 hC hCw
    fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      refine ⟨by
        show al.length < 2 ^ 64; rw [← hV0.1.2.1.1]; exact BitVec.isLt _, fun ml _ _ h => ?_⟩
      simp only [Model.GluedWeightRust.queries.injEq] at h
      have : LOf regs ≤ 30 := hsum.2
      omega
  have hrunX := runAt_keep hrun hB hP.down hre ht0 (by omega) (fun b hb => ?_) hnX
  refine hok _ _ ⟨⟨⟨⟨rfl, ?_, ?_, K2.1, K2.2⟩, ⟨xl_keep hRB.1 fun c hc => ?_,
    by rw [lAX, kF _ (by decide) (by decide) (by decide), ← lAM]; exact hRB.2.1, hXB⟩, ?_⟩, s, rate, rl, c, al,
    rs, sub, nb, nr, op, ov, qs, lam, b, hVX, ?_, ?_, hrunX⟩, by omega⟩
  · show M.getMem (top + 18446744073709551152#64) + 1#64 = _
    rw [K2.1.2.1.1, hK.2.1.1]
  · show R .x27 = _
    rw [h27, ← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  · unfold Ground; rw [kX _ (.inr (by omega)) (by omega) (by omega)]; exact hgr
  · rw [c1Slot, x128, w118, w128, v19, xor_fst, xor_fst, show lam * ov + c = c + lam * ov from add_comm _ _]
  · have hc2 : M.getMem (top + 18446744073709551224#64) = (Model.limbs c).2 := hV0.1.2.2.2.1
    rw [Tactic.rf_get_x23, v24, hc2, v8, xor_snd, xor_snd, show lam * ov + c = c + lam * ov from add_comm _ _]
  · rcases hb with hb | hb
    · exact kX b (.inl (by omega)) (by omega) (by omega)
    · exact kX b (.inr (by omega)) (by omega) (by omega)

set_option rv_sym.heap true in
/-- **The level's end with values** (steps 608 to 623): the next root copied over the root (`mt_digest_copy`,
    `mt_wg_root`), the run kept (`mt_run_tr`) and, past `mE`, the next level's (`whirLevelsRust` at `lv + 1`), to the
    level loop's head with `VInvF (lv + 1)`; or, the levels done, the exit, the run failing since no pair is left. -/
theorem le_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need) (hmc : VerifyWhirB.McW env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInvF env ret top regs m fp N0 (lv + 1) G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, KDF env ret top regs m fp N0 lv G cfg basis R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 4 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h21, h27, hK, hG⟩, hRB, hgr⟩, s, rate, rl, c, al, rs, sub, nb, nr, op, ov, qs, lam, b, hV0,
    w128, v23, hrun⟩, hlen⟩
  have hF := PLift.up (And.intro hV0 (And.intro w128 (And.intro v23 hrun)))
  clear hV0 w128 v23 hrun
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hb8 : M.getMem (top + 18446744073709551096#64) = regs .x15 := hK.2.1.2.2.2.2.2.2.2.2.2.1
  have hrw : InWin env (M.getMem (top + 18446744073709551096#64)) 32 := hb8 ▸ hpre.2.2.2.2.1
  have hra : (M.getMem (top + 18446744073709551096#64)).toNat % 8 = 0 := hb8 ▸ hpre.2.2.2.2.2.1
  have hrt : top.toNat ≤ (M.getMem (top + 18446744073709551096#64)).toNat := hb8 ▸ hro
  have hA1 := hpre.2.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h21 h27)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have htop : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro hRB (And.intro hgr hlen))))
  clear hK hG hRB hgr hlen
  rv_symT hp stop [102, 1250] with [hL, hlim] using [hmc]
  all_goals
    obtain ⟨hK, hG, hRB, hgr, hlen⟩ := hX.down
    have hlay := env.layout
    have hlt := hrw.lt
    have e1368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  · have h32 : (32#64 : Word).toNat = 32 := rfl
    rw [h32]
    have hTl := hW.top_le
    refine .inr ⟨.inr ⟨by omega, by unfold InWin at hrw; omega⟩, .inr (by omega), ?_, .inr (by omega)⟩
    exact (show InWin env (top + 18446744073709551368#64) 32 from .inr ⟨by omega, by omega⟩).inWindow hW
  all_goals
    have hP' := hP.down
    have hout : ∀ a, CopyOut (updReg (Tactic.rf (R Reg.x0) L.s36.hi (top + 18446744073709550912#64) (R Reg.x3)
        (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (M.getMem (top + 18446744073709551096#64))
        (top + 18446744073709551368#64) (32#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
        (R Reg.x18) (M.getMem (top + 18446744073709551096#64)) (R Reg.x20)
        (M.getMem (top + 18446744073709551152#64) + 1#64) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25)
        (R Reg.x26) (M.getMem (top + 18446744073709551216#64)) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
        Reg.x1 (L.base + 2456#64)) M a → InRange (regs .x15) 32 a := fun a ha => by
      simp only [CopyOut, DwordsOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        toNat_alignToDword] at ha
      unfold InRange; rw [← hb8]; simp only [BitVec.toNat_ofNat] at ha; omega
    obtain ⟨-, -, -, -, -, -, -, hA1, hA2, -⟩ := hP'
    have hT := VerifyWhirT.tr_root hK.1 hO0 (by tn) (by omega) hA1 hA2 hret1_14 (fun a ha => .inr (hout a ha))
    obtain ⟨B1, rd⟩ := VerifyWhirT.base_call hK.1 hlim htr hro hret1_14 hret1_20 hret1_15
      (fun a ha => .inr (.inr (hout a ha))) keep1_1 hT.1 hT.2
    have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 => by
      have e := fr_toNat' (top := top) h1 (by omega)
      exact rd _ (by omega) fun ho => by have := hout _ ho; unfold InRange at this; omega
    have K1 := VerifyWhirT.km_keep hK B1 hret1_14.1 fun c h1 _ => kf c h1
    have G1 := VerifyWhirT.gm_keep hG hret1_14.1
      (fun c hc' => kf c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> decide))
      fun b h1 h2 => by
        have hb := VerifyWhirT.gm_live hG b h1 h2
        refine hret1_14.2.2 b fun hw => ?_
        rcases hw with hw | hw | hw | hw
        · omega
        · omega
        · subst hw; omega
        · have := hout b hw; unfold InRange at this; omega
    obtain ⟨x1, x2, hlvL, -, -, -, x7⟩ := xl_get hRB.1
    obtain ⟨hV0, w128, v23, hrun⟩ := hF.down
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := hK.2.1
    obtain ⟨-, wm, aV, aP, aF, -, -, -, -, hV⟩ := K1
    have hA27 : (M.getMem (top + 18446744073709551216#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
      rw [hK.2.2.2.2.2.2.2.2.2]; exact hRB.2.1
    obtain ⟨-, -, -, -, lG1⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m1
    obtain ⟨-, -, -, -, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lG1 lGM
    refine hlv _ _ ⟨⟨⟨rfl, ?_, hb8, w11, w9, w13, ?_, w3.symm, w4, w5, w6, w7, w8, B1, wm.2.2.2.2.2.2.2.2.2.2.2.1,
      aV, ?_, aP, G1.1, aF, G1.2.1, G1.2.2⟩, x1, x2, ?_, ?_, ?_, x7, ?_⟩, ?_⟩
    · show M.getMem (top + 18446744073709551152#64) + 1#64 = _
      rw [w1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    · show lv + 1 < (M.getMem (top + 18446744073709551016#64)).toNat
      refine Nat.lt_of_le_of_ne w2 fun he => hc ?_
      rw [w1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, he]
      exact BitVec.ofNat_toNat _ _ |>.trans (by simp)
    · rw [← hV, kf _ (by decide)]; rfl
    · unfold Ground at hgr ⊢
      rw [rd _ (by omega) fun ho => by
        have h1 := hout _ ho; unfold InRange at h1; unfold Apart at hA1
        simp only [Layouts.Transcript.byteSize] at hA1; omega]
      exact hgr
    · show (M.getMem (top + 18446744073709551216#64)).toNat = _
      rw [hA27, VerifyWhirB.aOf_succ hlvL]
    · show XB env top (LOf regs) fp N0 (M.getMem (top + 18446744073709551216#64)).toNat
        (VerifyWhirB.remN (LOf regs) (VerifyWhirB.nOf regs m) (lv + 1) (M.getMem (top + 18446744073709551216#64)).toNat
          (VerifyWhirB.qsOf (LOf regs) (regs .x12).toNat)) m1
      rw [hA27]
      refine VerifyWhirB.xb_frame hRB.2.2 hG.1.1 hret1_14 (fun b hb => ?_) (by have := hret1_19; omega)
        (Nat.le_refl _) fun c hc => kf c (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have := hout b hb; unfold InRange at this; omega
    · unfold GLen
      rw [lG1, kf _ (by decide), ← lGM, VerifyWhirB.aOf_succ hlvL]
      have := VerifyWhirB.four_le_F (LOf regs) lv hlvL
      omega
    · have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
        have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
        simp only [Layouts.Transcript.byteSize] at *; omega
      have hHK : HeapKept env M m1 := ⟨hret1_14.1, fun b hb => hret1_14.getMem_below_next hnM hb fun ho => by
        have := hout b ho; unfold InRange at this; omega⟩
      have hdrop : (pairsOf cfg).drop (lv + 1) = rl := by rw [List.drop_add_one_eq_tail_drop, hV0.1.1]; rfl
      obtain ⟨-, -, cA1, pA1, lA1⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 m1
      obtain ⟨-, -, cAM, pAM, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      obtain ⟨-, -, cR1, pR1, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 m1
      obtain ⟨-, -, cRM, pRM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
      obtain ⟨-, -, cG1, pG1, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m1
      obtain ⟨-, -, cGM, pGM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
      simp only [BitVec.reduceAdd] at pA1 lA1 pAM lAM pR1 pRM pG1 pGM
      have cA : vecCap m1 (VerifyWhirW.hA top) = vecCap M (VerifyWhirW.hA top) := by
        rw [cA1, cAM]; exact kf _ (by decide)
      have pA : vecPtr m1 (VerifyWhirW.hA top) = vecPtr M (VerifyWhirW.hA top) := by
        rw [pA1, pAM]; exact kf _ (by decide)
      have lA : vecLen m1 (VerifyWhirW.hA top) = vecLen M (VerifyWhirW.hA top) := by
        rw [lA1, lAM]; exact kf _ (by decide)
      have cR : vecCap m1 (VerifyWhirW.hR top) = vecCap M (VerifyWhirW.hR top) := by
        rw [cR1, cRM]; exact kf _ (by decide)
      have pR : vecPtr m1 (VerifyWhirW.hR top) = vecPtr M (VerifyWhirW.hR top) := by
        rw [pR1, pRM]; exact kf _ (by decide)
      have cG : vecCap m1 (VerifyWhirW.hG top) = vecCap M (VerifyWhirW.hG top) := by
        rw [cG1, cGM]; exact kf _ (by decide)
      have pG : vecPtr m1 (VerifyWhirW.hG top) = vecPtr M (VerifyWhirW.hG top) := by
        rw [pG1, pGM]; exact kf _ (by decide)
      have lG : vecLen m1 (VerifyWhirW.hG top) = vecLen M (VerifyWhirW.hG top) := by
        rw [lG1, lGM]; exact kf _ (by decide)
      have hwg := hV0.2.2.1
      have hd1 : DigestAt m1 (regs .x15) nr := by
        rw [← hb8]
        exact mt_digest_copy hV0.1.2.2.2.2.1 (by unfold InWin at hrw; omega) fun k hk => hret1_17 k hk
      have hW1 := mt_wg_root hwg hG.1.1 hHK pG lG cG pA cA pR cR hd1
      refine ⟨⟨c + lam * ov + lam * lam * b, al, s.glued ++ [mtOod lam al op] ++ [mtQry regs lam al qs], nr⟩,
        ?_, ?_, ?_, evecF_keep hV0.1.2.1 hK.2.2.1 hHK pA lA, hW1, ?_⟩
      · rw [hdrop]
        refine mt_run_tr hrun ha360 hHK (fun b hb => rd b (by unfold InRange at hb; omega) fun ho => by
          have h1 := hout b ho; unfold InRange at h1 hb; unfold Apart at hA1
          simp only [Layouts.Transcript.byteSize] at hA1 hb; omega) fun b hb => ?_
        have hq := hK.1.2.2.1.2.1
        have hpm := hK.1.2.2.2
        simp only [Layouts.Transcript.proof] at hb hq
        rcases hq with hq | hq
        · exact hHK.2 b (by
            unfold InRange at hb; simp only [Layouts.Proof.byteSize] at hq hb
            omega)
        · refine rd b (by unfold InRange at hb; omega) fun ho => ?_
          have h1 := hout b ho
          unfold InRange at h1 hb; unfold Apart at hA2
          rw [← hpm] at hA2
          simp only [Layouts.Proof.byteSize] at hA2 hb; omega
      · rw [c1Slot, kf _ (by decide)]; exact w128
      · rw [Tactic.rf_get_x23]; exact v23
      · have hRt : RtF env top cfg M := hV0.1.2.2.2.2.2.2.2.2.2
        rw [Tactic.rf_get_x25]
        exact rtAt_heap hRt hHK (freshUp_eq cA pA) (freshUp_eq cG pG) fun h => absurd h Bool.false_ne_true
  · refine hexit _ _ ⟨rfl, B1, ?_⟩
    have hGn : G = none := by
      obtain ⟨w1, -⟩ := hK.2.1
      have e := congrArg BitVec.toNat hc
      rw [w1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, x2] at e
      obtain ⟨hf, hr, -⟩ := DeriveConfigW.shape hcfg
      have hpl : (pairsOf cfg).length = (foldsOf (LOf regs)).length := by
        simp only [pairsOf, List.length_zip, hf, hr, DeriveConfigW.length_foldsOf, DeriveConfigW.length_ratesOf,
          Nat.min_self]
      have hl6 := DeriveConfigW.length_foldsOf (LOf regs)
      have hrl : rl = [] := by
        have h0 : (pairsOf cfg).drop (lv + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [List.drop_add_one_eq_tail_drop, hV0.1.1] at h0; exact h0
      obtain ⟨tk, hGk, -⟩ := hrun
      rw [hGk]; subst hrl; rfl
    rw [hGn, Tactic.rf_get_x25]
    exact (by decide : (21#64 : Word) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag)

end Rv64mc.Proof.Whir.VerifyWhirW
