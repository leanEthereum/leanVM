/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidT

  The non-final level's glued pushes and end in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (program counters 1036 to 1250, `VerifyWhirT.gl1_ok`, `p1_ok`, `p2_ok`, `p3_ok` and `le_ok`'s). `glued` holds
  at most `aOf lv / 2` claims at level `lv` (`GLen`, two per non-final level of at least four folds), so its capacity
  when full is at most `15` (`len_cap`) and a grow stays within `ggN`; past the first push the bound, raised by `2`
  per push, is carried beside the join invariants. A grow moves the claims to a buffer
  above `NEXT`, hence above `N0` (`xb_grown`); a push adds one claim `GOk` at `log_n` and `alphas.len()`, raising
  `gSum` by its `gwN` (`xb_push`): `0` for the `Ood` claim, `iwN mu q` for the `Queries` claim, paid by `kG2`. The
  level's end copies the next root (`memcpy`, keeping `NEXT`) and reaches the next level's head with `VInvB`.

  ## Main definitions

  * `GgW`, `McW`

  ## Main results

  * `len_cap`, `grown_words`, `xb_grown`, `vf_keep`, `xb_push`, `aOf_succ`, `four_le_F`
  * `gl1_okB`, `p1_okB`, `p2_okB`, `p3_okB`, `le_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs
import Rv64mc.Proof.Whir.VerifyWhirB.RoundM

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (QE KA KB KC KD KM GM km_of_qm kg_st kg_call0 kg_grow fr_store fr_toNat')
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `RawVec<GluedClaim>::grow_one` with no abort and its heap use (`BoolB1a2.growOneGluedClaimW`'s form). -/
def GgW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.GrowOneB.GrowOnePreB env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize)
    (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.GluedClaim.byteSize regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowOneB.growOneBudget Layouts.GluedClaim.byteSize regs m)
    GrowOut

/-- `memcpy` keeping `NEXT` (`BoolB1a.memcpyN`'s form). -/
def McW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (CopyPreT false env)
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`glued`'s length at a grow**: at most `24`, from `2 len ≤ aOf lv + 2` and `log_n ≤ 30`. -/
theorem len_cap {env : Env} {regs : Reg → Word} {lv n : Nat} {qp ql : Word}
    (hQ : DeriveConfigT.QueriesOk env (regs .x11).toNat (regs .x12).toNat qp ql)
    (hl : lv < (foldsOf (LOf regs)).length) (hn : 2 * n ≤ aOf (LOf regs) lv + 2) : n ≤ 24 := by
  have h1 := sum_le hQ
  have h2 := pre_le (LOf regs) lv hl
  change (foldsOf (LOf regs)).sum + 2 ≤ LOf regs ∧ LOf regs ≤ 30 at h1
  omega

/-- **The words of an 80-byte element copied by a grow** of its vector. -/
theorem grown_words {env : Env} {M X : MachineState} {h : Word} {need k : Nat} (hV : VecT env M h 80)
    (hG : Grown env M X h need 80) (hR : RawVecT env X h 80) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hcap : (vecCap M h).toNat ≤ (vecCap X h).toNat) (hk : k < (vecLen M h).toNat) :
    ∀ c : Nat, c ≤ 72 → c % 8 = 0 → X.getMem (vecPtr X h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c) =
      M.getMem (vecPtr M h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c) := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hV
  obtain ⟨-, -, hb', -⟩ := id hR
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb hb'
  obtain ⟨-, -, hby⟩ := hG
  change ∀ k, k < (vecCap M h).toNat * 80 →
    X.getByte (vecPtr X h + BitVec.ofNat 64 k) = M.getByte (vecPtr M h + BitVec.ofNat 64 k) at hby
  have hlay := env.layout
  have hkc : k < (vecCap M h).toNat := by omega
  rcases hb with hb | ⟨-, hb, ha⟩
  · omega
  rcases hb' with hb' | ⟨h0', hb', ha'⟩
  · omega
  unfold Env.Live at hb hb'
  have hw' := (BufT.inWin (.inr ⟨h0', hb', ha'⟩) hnx).resolve_left (by
    intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega)
  unfold InWin at hw'
  have e : (vecPtr X h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr X h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  have eo : (vecPtr M h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  intro c hc hc8
  have e1 : (vecPtr X h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
      (vecPtr X h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), e]
  have e2 : (vecPtr M h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
      (vecPtr M h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), eo]
  refine Transcript.getMem_of_bytes (by rw [e1]; omega) (by rw [e2]; omega) fun b hb8 => ?_
  have := hby (80 * k + c + b) (by omega)
  rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
    ← BitVec.add_assoc] at this

/-- **`XB` across `glued`'s grow**: its claims copied to the new buffer, which lies above `NEXT` before it, the
    length and `alphas`' capacity and pointer kept, the folds kept, the budget spent at most what `NEXT` rose. -/
theorem xb_grown {env : Env} {top fp : Word} {L N0 A k k' need : Nat} {M X : MachineState}
    (h : XB env top L fp N0 A k M) (hV : VecT env M (top + 18446744073709551320#64) 80)
    (hG : Grown env M X (top + 18446744073709551320#64) need 80)
    (hR : RawVecT env X (top + 18446744073709551320#64) 80) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hcap : (vecCap M (top + 18446744073709551320#64)).toNat ≤ (vecCap X (top + 18446744073709551320#64)).toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k)
    (hf : ∀ j, j < (foldsOf L).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)))
    (hl : vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64))
    (hA : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64) →
      X.getMem (top + c) = M.getMem (top + c)) : XB env top L fp N0 A k' X := by
  have hw := fun {j : Nat} (hj : j < (vecLen M (top + 18446744073709551320#64)).toNat) =>
    grown_words (k := j) hV hG hR hnx hcap hj
  obtain ⟨-, -, cAM, pAM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  have cA : vecCap X (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64) := by
    rw [cAX, cAM]; exact hA _ (.inl rfl)
  have pA : vecPtr X (top + 18446744073709551296#64) = vecPtr M (top + 18446744073709551296#64) := by
    rw [pAX, pAM]; exact hA _ (.inr rfl)
  have hgs : gSum X (vecPtr X (top + 18446744073709551320#64)) (vecLen X (top + 18446744073709551320#64)).toNat =
      gSum M (vecPtr M (top + 18446744073709551320#64)) (vecLen M (top + 18446744073709551320#64)).toNat := by
    rw [hl]
    refine gSum_congr fun j hj => gwN_of_words ?_ (hw hj 16 (by omega) (by omega)) (hw hj 48 (by omega) (by omega))
    simpa using hw hj 0 (by omega) (by omega)
  have hfr := hG.2.1.1
  rw [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq] at hfr
  obtain ⟨h4, h5⟩ := xb_n0 h
  refine xb_of (by rw [hgs]; have := xb_fitG h; omega) (fun j hj => ?_) (fun j hj => (hf j hj).trans (xb_folds h j hj))
    h4 (by omega) (by have := xb_freshA h; unfold FreshN at this ⊢; rw [cA, pA]; exact this) (.inr (by omega))
  rw [hl] at hj
  exact gOk_of_words (xb_gok h j hj) hn (Nat.le_refl _) (hw hj)

/-- **The level's values kept** by a memory with `NEXT` no lower, agreeing on the words they read. -/
theorem vf_keep {env : Env} {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState}
    (h : VF env top regs lv M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, (c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨ c = 18446744073709551000#64 ∨
      c = 18446744073709550928#64 ∨ c = 18446744073709550936#64 ∨ c = 18446744073709551504#64 ∨
      c = 18446744073709551496#64 ∨ c = 18446744073709551248#64 ∨ c = 18446744073709551272#64 ∨
      c = 18446744073709551360#64 ∨ c = 18446744073709551200#64) → X.getMem (top + c) = M.getMem (top + c)) :
    VF env top regs lv X := by
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l3X⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, l3M⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  simp only [BitVec.reduceAdd] at l1X l1M l2X l2M l3X l3M
  unfold VF at h ⊢
  rw [hk _ (.inl rfl), hk _ (.inr (.inl rfl)), hk _ (.inr (.inr (.inl rfl))), hk _ (.inr (.inr (.inr (.inl rfl)))),
    hk _ (.inr (.inr (.inr (.inr (.inl rfl))))), hk _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
    hk _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))), l1X, l2X, l3X,
    hk _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),
    hk _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),
    hk _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),
    hk _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))), ← l1M, ← l2M, ← l3M]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := h
  exact ⟨v1, v2.imp id (fun h => by omega), v3, v4, v5.imp id (fun h => by omega), v6,
    v7.imp id (fun h => by omega), v8, v9, v10, v11⟩

/-- **`XB` across a push into `glued`**: the new claim at `ptr + 80 len`, below the capacity, `GOk`, its
    evaluation budget paid from the budget; the memory below it, `alphas`' capacity and pointer and `glued`'s kept,
    `glued`'s length raised. -/
theorem xb_push {env : Env} {top fp : Word} {L N0 A k k' : Nat} {M X : MachineState}
    (h : XB env top L fp N0 A k M) (hV : VecT env M (top + 18446744073709551320#64) 80)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hb : (env.next X).toNat + k' + gwN X (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat)) ≤ (env.next M).toNat + k)
    (hk : ∀ b : Word, b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
      80 * (vecLen M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b)
    (hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551320#64 ∨
      c = 18446744073709551328#64) → X.getMem (top + c) = M.getMem (top + c))
    (hl : (vecLen X (top + 18446744073709551320#64)).toNat = (vecLen M (top + 18446744073709551320#64)).toNat + 1)
    (hok : GOk env X L A (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat))) :
    XB env top L fp N0 A k' X := by
  have hlay := env.layout
  have hnx := env.heapEnd.isLt
  obtain ⟨h4, h5⟩ := xb_n0 h
  have hfg := xb_freshG h
  have hfit := xb_fit h
  obtain ⟨-, ⟨-, -, hb', -⟩, hlc⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb'
  rcases hb' with hb' | ⟨-, hb', -⟩
  · omega
  unfold Env.Live at hb'
  have hN0 : N0 ≤ (vecPtr M (top + 18446744073709551320#64)).toNat := by
    unfold FreshN at hfg
    rcases hfg with e | e
    · rw [e] at hlt; simp at hlt
    · exact e
  obtain ⟨-, -, cAM, pAM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cGM, pGM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cGX, pGX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  have cA : vecCap X (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64) := by
    rw [cAX, cAM]; exact hh _ (.inl rfl)
  have pA : vecPtr X (top + 18446744073709551296#64) = vecPtr M (top + 18446744073709551296#64) := by
    rw [pAX, pAM]; exact hh _ (.inr (.inl rfl))
  have cG : vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
    rw [cGX, cGM]; exact hh _ (.inr (.inr (.inl rfl)))
  have pG : vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
    rw [pGX, pGM]; exact hh _ (.inr (.inr (.inr rfl)))
  have hw : ∀ j, j < (vecLen M (top + 18446744073709551320#64)).toNat → ∀ c : Nat, c ≤ 72 → c % 8 = 0 →
      X.getMem (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) =
        M.getMem (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) :=
    fun j hj c hc _ => by
      have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
          (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
      exact hk _ (by rw [toNat_add_ofNat (by omega), e]; omega)
  have hgs : gSum X (vecPtr X (top + 18446744073709551320#64)) (vecLen X (top + 18446744073709551320#64)).toNat =
      gSum M (vecPtr M (top + 18446744073709551320#64)) (vecLen M (top + 18446744073709551320#64)).toNat +
        gwN X (vecPtr M (top + 18446744073709551320#64) +
          BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat)) := by
    rw [pG, hl, gSum]
    congr 1
    refine gSum_congr fun j hj => gwN_of_words ?_ (hw j hj 16 (by omega) (by omega)) (hw j hj 48 (by omega) (by omega))
    simpa using hw j hj 0 (by omega) (by omega)
  refine xb_of (by rw [hgs]; have := xb_fitG h; omega) (fun j hj => ?_) (fun j hj => ?_) h4 (by omega)
    (by have := xb_freshA h; unfold FreshN at this ⊢; rw [cA, pA]; exact this)
    (by unfold FreshN at hfg ⊢; rw [cG, pG]; exact hfg)
  · rw [hl] at hj
    rw [pG]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact gOk_of_words (xb_gok h j hj) hn (Nat.le_refl _) (hw j hj)
    · exact hok
  · have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
    rw [hk _ (by rw [e]; omega)]
    exact xb_folds h j hj

/-- The alphas drawn before the next level. -/
theorem aOf_succ {L lv : Nat} (hl : lv < (foldsOf L).length) : aOf L (lv + 1) = aOf L lv + FOf L lv := by
  rw [aOf, List.sum_take_succ _ _ hl]; simp [aOf, FOf, hl]

/-- Every fold is at least `4`. -/
theorem four_le_F (L j : Nat) (hj : j < (foldsOf L).length) : 4 ≤ FOf L j := by
  unfold FOf foldsOf at *
  rcases j with _ | j
  · simp
  · simp only [List.length_cons, List.length_replicate] at hj
    simp [List.getD_eq_getElem?_getD, show j < (L - 12) / 4 + 1 by omega]

/-- The level's frame words kept by the scratch stores: outside `[top - 440, top - 320)`. -/
theorem scr_arith {t a : Nat} (ht : 704 ≤ t) (h1 : t - 600 ≤ a) (h3 : ¬ (t - 440 ≤ a ∧ a < t - 320)) :
    t - 704 ≤ a ∧ a ≠ t - 424 ∧ a ≠ t - 408 := by omega

/-- A word at or above `top` misses the frame. -/
theorem hi_arith {t a : Nat} (ht : 704 ≤ t) (h : t ≤ a) :
    t - 704 ≤ a ∧ a ≠ t - 424 ∧ a ≠ t - 408 ∧ a ≠ t - 296 ∧ a ≠ t - 288 := by omega

-- `VerifyWhirT.gl1_ok`'s run with `RB`, the tag and the values carried through the call and the grow.
set_option maxHeartbeats 750000 in
set_option rv_sym.heap true in
/-- **To the first push with no abort** (steps 518 to 536). -/
theorem gl1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GgW env p L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, KAB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, QEB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, hQ⟩, hRB, hg, hVF, hlen⟩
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
    generalize (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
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
      vf_keep hVF hFY.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kY _ (by tn) (by tn) (by tn)
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    have hfit := xb_fit hRBY.2.2
  · obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
    simp only [BitVec.reduceAdd] at cX lX
    refine hok _ _ ⟨⟨rfl, rfl, by rw [lX, kw _ _ (.inr rfl)]; rfl, by rw [cX, kw _ _ (.inl rfl)]; rfl, ?_,
      (KG2 _).1, G2⟩, rb_mono hRBY ?_, hgY, hVFY, ?_⟩
    · rw [lX, cX, kw _ _ (.inr rfl), kw _ _ (.inl rfl)]
      exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
    · unfold kG1 kE; omega
    · unfold GLen at hlen ⊢; rw [lX, kw _ _ (.inr rfl), ← lM]; exact hlen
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
    refine hok _ _ ⟨⟨rfl, rfl, by rw [l3, lX, kw _ _ (.inr rfl)]; rfl, by rw [cY]; rfl, ?_, K3, G3⟩,
      ⟨xl_keep hRBY.1 fun c hc => ?_, ?_, hXB2⟩, ?_, ?_, ?_⟩
    · rw [l3, lX, kw _ _ (.inr rfl), hc, ← kw _ _ (.inl rfl), ← cX]
      exact c3
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kM2 _ (by tn) (by tn) (by tn)
    · rw [lA2, kM2 _ (by tn) (by tn) (by tn), ← lAY]; exact hRBY.2.1
    · unfold Ground; rw [kM2 _ hx10.1 hx10.2.2.2.1 hx10.2.2.2.2]; exact hgY
    · exact vf_keep hVFY hret2_14.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kM2 _ (by tn) (by tn) (by tn)
    · unfold GLen at hlen ⊢; rw [l3, lX, kw _ _ (.inr rfl), ← lM]; exact hlen

set_option rv_sym.heap true in
/-- **The `Ood` claim pushed with no abort** (steps 537 to 554). -/
theorem p1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, KBB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KAB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h9, h26, hlt, hK, hG⟩, hRB, hgr, hVF, hlen⟩
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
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
    obtain ⟨-, b2, -, -, b5⟩ := VerifyWhirT.gm_buf hG hlt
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
  have x0 : X.getMem g = 18446744073709551615#64 := by
    rw [← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
  have x24 : X.getMem (g + 24#64) = M.getMem (top + 18446744073709551000#64) := by
    rw [← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
  have x72 : X.getMem (g + 72#64) = M.getMem (top + 18446744073709551216#64) := by
    rw [← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
  have hnX : env.next X = env.next M := kX _ (.inr (by omega)) (by omega)
  have hgg : g = vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [eg, toNat_add_ofNat (by omega)])
  obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hRB.1
  have hpre := pre_le (LOf regs) lv hlvL
  have hsum := sum_le hK.2.1.2.2.2.2.2.2.2.1
  have hA : (M.getMem (top + 18446744073709551216#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
    rw [hK.2.2.2.2.2.2.2.2.2]; exact hRB.2.1
  have hmu := hVF.2.2.1
  have hl1 : (vecLen X (top + 18446744073709551320#64)).toNat =
      (vecLen M (top + 18446744073709551320#64)).toNat + 1 := by
    rw [l1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hok' : GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv) g := by
    have hsum' : (foldsOf (LOf regs)).sum + 2 ≤ LOf regs := hsum.1
    refine ⟨by rw [x72, hA], fun _ => by rw [x24, x72, hmu, hA]; unfold muOf; omega, fun e => absurd x0 e⟩
  have hXB : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) (kG1 regs m lv) X := by
    rw [hgg] at hok' x0
    refine xb_push hRB.2.2 hG.1.1 hlt (by rw [hnX]) ?_ (fun b hb' => kX b (.inl (by omega)) (by omega))
      (fun c hc => ?_) hl1 hok'
    · rw [hnX, show gwN X _ = 0 by simp [gwN, x0]]; omega
    · rcases hc with rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
  obtain ⟨-, -, -, -, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lAX lAM
  refine hok _ _ ⟨⟨⟨rfl, l1.symm, rfl, by rw [c1]; exact h26, by rw [p1, pM]; rfl, ?_, K1, G1⟩,
    ⟨xl_keep hRB.1 fun c hc => ?_, by rw [lAX, kF _ (by decide) (by decide), ← lAM]; exact hRB.2.1, hXB⟩, ?_,
    vf_keep hVF (by rw [hnX]) fun c hc => ?_⟩, by unfold GLen at hlen; omega⟩
  · show _ = X.getMem (top + 18446744073709551216#64)
    rw [← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
    rfl
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
  · unfold Ground; rw [kX _ (.inr (by omega)) (by omega)]; exact hgr
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact kF _ (by decide) (by decide)

-- `VerifyWhirT.p2_ok`'s run with `RB`, the tag and the values carried through the calls and the grow.
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **Room for the second claim with no abort** (steps 555 to 573). -/
theorem p2_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GgW env p L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, KCB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KBB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h25, h259, h26, h20, h27, hK, hG⟩, hRB, hgr, hVF⟩, hlen⟩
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
      vf_keep hVF hF2.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kf _ (by decide)
    have hlen2 : 2 * (vecLen m2 (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 := by
      rw [l2]; exact hlen
    obtain ⟨-, -, cM, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    have hfit := xb_fit hRB2.2.2
  · refine hok _ _ ⟨⟨⟨rfl, l2.symm, h9, p2.symm, by rw [kf _ (by decide)]; exact h27, ?_, K2, G2⟩,
      rb_mono hRB2 ?_, hgr2, hVF2⟩, hlen2⟩
    · rw [l2, c2]
      exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
    · unfold kG1 kG2; omega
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
    have hXB3 : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) (kG2 regs m lv) m3 := by
      refine xb_grown hRB2.2.2 G2.1.1 ⟨hret3_16, hret3_17, hret3_18⟩ ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
        hret3_14.2.1 c3.le hret3_14.1 ?_ (folds_frame hRB2.2.2 hret3_14 fun b hb => ?_) l3 fun c hc => ?_
      · unfold kG1 kG2; omega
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
    refine hok _ _ ⟨⟨⟨rfl, by rw [l3, l2]; rfl, h9, by rw [pY]; rfl, by rw [k3, kf _ (by decide)]; exact h27, ?_,
      K3, G3⟩, ⟨xl_keep hRB2.1 fun c hc => ?_, ?_, hXB3⟩, ?_, ?_⟩, by rw [l3]; exact hlen2⟩
    · rw [l3, l2, hc, ← c2]
      exact c3
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kM3 _ (by tn) (by tn) (by tn)
    · rw [lA3, kM3 _ (by tn) (by tn) (by tn), ← lA2]; exact hRB2.2.1
    · unfold Ground; rw [kM3 _ hx10.1 hx10.2.2.2.1 hx10.2.2.2.2]; exact hgr2
    · exact vf_keep hVF2 hret3_14.1 fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kM3 _ (by tn) (by tn) (by tn)

-- `VerifyWhirT.p3_ok`'s run with `XB` rebuilt over the ten stores of the pushed claim.
set_option maxHeartbeats 1080000 in
set_option rv_sym.heap true in
/-- **The `Queries` claim pushed with no abort** (steps 574 to 607). -/
theorem p3_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, KDB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 4 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KCB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h25, h259, h20, h27, hlt, hK, hG⟩, hRB, hgr, hVF⟩, hlen⟩
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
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
    obtain ⟨-, b2, -, -, b5⟩ := VerifyWhirT.gm_buf hG hlt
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
      X.getMem (g + 32#64) = M.getMem (top + 18446744073709551496#64) ∧
      X.getMem (g + 40#64) = M.getMem (top + 18446744073709551504#64) ∧
      X.getMem (g + 48#64) = M.getMem (top + 18446744073709551200#64) ∧ X.getMem (g + 72#64) = R .x27 := by
    rw [← hXe]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
  obtain ⟨x0, x8, x16, x32, x40, x48, x72⟩ := xv
  have hnX : env.next X = env.next M := kX _ (.inr (by omega)) (by omega) (by omega)
  have hgg : g = vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [eg, toNat_add_ofNat (by omega)])
  obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hRB.1
  have hpre := pre_le (LOf regs) lv hlvL
  have hsum := sum_le hK.2.1.2.2.2.2.2.2.2.1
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
  have hok' : GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv) g := by
    refine ⟨by rw [x72, hA], fun e => absurd e htag, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [x8, x16]; exact hqP.imp id fun h => .inl (by rw [hnX]; omega)
    · rw [x32, x40]; exact hwP.imp id fun h => .inl (by rw [hnX]; omega)
    · rw [x48, x72, hmu, hA]; unfold muOf; omega
  have hgw : gwN X g = GluedWeightEvaluateB.iwN (muOf regs lv) (qOf regs lv) := by
    simp only [gwN, htag, ↓reduceIte, x48, x16, hmu, hq]
  have hXB : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv)
      (remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv)
        (qsOf (LOf regs) (regs .x12).toNat)) X := by
    rw [hgg] at hok' hgw
    refine xb_push hRB.2.2 hG.1.1 hlt (by rw [hnX]) ?_ (fun b hb' => kX b (.inl (by omega)) (by omega) (by omega))
      (fun c hc => ?_) hl1 hok'
    · rw [hnX, hgw]; unfold kG2; omega
    · rcases hc with rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lAX lAM
  refine hok _ _ ⟨⟨⟨rfl, ?_, ?_, K2.1, K2.2⟩, ⟨xl_keep hRB.1 fun c hc => ?_,
    by rw [lAX, kF _ (by decide) (by decide) (by decide), ← lAM]; exact hRB.2.1, hXB⟩, ?_⟩, by omega⟩
  · show M.getMem (top + 18446744073709551152#64) + 1#64 = _
    rw [K2.1.2.1.1, hK.2.1.1]
  · show R .x27 = _
    rw [h27, ← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
  · unfold Ground; rw [kX _ (.inr (by omega)) (by omega) (by omega)]; exact hgr

set_option rv_sym.heap true in
/-- **The level's end with no abort** (steps 608 to 623): to the next level's head with `VInvB (lv + 1)`, or the
    exit. -/
theorem le_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need) (hmc : McW env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInvB env ret top regs m fp N0 (lv + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, KDB env ret top regs m fp N0 lv R X ∧
      2 * (vecLen X (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv + 4 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h21, h27, hK, hG⟩, hRB, hgr⟩, hlen⟩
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
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := hK.2.1
    obtain ⟨-, wm, aV, aP, aF, -, -, -, -, hV⟩ := K1
    obtain ⟨x1, x2, hlvL, -, -, -, x7⟩ := xl_get hRB.1
    have hA27 : (M.getMem (top + 18446744073709551216#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
      rw [hK.2.2.2.2.2.2.2.2.2]; exact hRB.2.1
    obtain ⟨-, -, -, -, lG1⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m1
    obtain ⟨-, -, -, -, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lG1 lGM
    refine hlv _ _ ⟨⟨rfl, ?_, hb8, w11, w9, w13, ?_, w3.symm, w4, w5, w6, w7, w8, B1, wm.2.2.2.2.2.2.2.2.2.2.2.1,
      aV, ?_, aP, G1.1, aF, G1.2.1, G1.2.2⟩, x1, x2, ?_, ?_, ?_, x7, ?_⟩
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
      rw [hA27, aOf_succ hlvL]
    · show XB env top (LOf regs) fp N0 (M.getMem (top + 18446744073709551216#64)).toNat
        (remN (LOf regs) (nOf regs m) (lv + 1) (M.getMem (top + 18446744073709551216#64)).toNat
          (qsOf (LOf regs) (regs .x12).toNat)) m1
      rw [hA27]
      refine xb_frame hRB.2.2 hG.1.1 hret1_14 (fun b hb => ?_) (by have := hret1_19; omega) (Nat.le_refl _)
        fun c hc => kf c (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have := hout b hb; unfold InRange at this; omega
    · unfold GLen
      rw [lG1, kf _ (by decide), ← lGM, aOf_succ hlvL]
      have := four_le_F (LOf regs) lv hlvL
      omega
  · exact hexit _ _ ⟨rfl, B1⟩

end Rv64mc.Proof.Whir.VerifyWhirB
