/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundQMem

  The round's locals across its pushes in `verify_whir::<verify_stacked_opening::{closure#1}>` (template steps 222
  to 230 and 119 to 125): `alpha` pushed onto `alphas` (`EVecF … (al ++ [alpha])`), the round `⟨alpha, beta⟩` onto
  the rounds (`RVecF … (rs ++ [⟨alpha, beta⟩])`), each store keeping the other buffer (apart, `RdF`'s `ApartV`), the
  glued claims and the root (`WG`, apart from both buffers by its `GAp`), the run's transcript (`runAt_keep`) and the
  frame's other words.

  ## Main results

  * `elist_app`, `evec_keep`, `evec_push`, `rvec_keep`, `rvec_push`: the locals' vectors kept and pushed
  * `wfoot_lt`, `gw_keep`, `wg_keep`: a glued weight and `WG` kept by a memory agreeing on their bytes and headers
    (`WgHdr`)
  * `f_push`: `RdF` across the challenge's push, `alphas` one longer, the run and the scratch words kept
  * `f_six`: `RdF` across the round's six stores, the rounds one longer, the run kept, the claim's second limb stored
-/

import Rv64mc.Proof.Whir.VerifyWhirW.TrKeep
import Rv64mc.Proof.Whir.VerifyWhirB.RoundQ

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Whir.VerifyWhirT (SM LvM PreT ApartV FreshV)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {M Z : MachineState}

/-! ## Vectors of `E`s -/

theorem eat_of {a : Word} {e : Word × Word} (h0 : Z.getMem a = e.1) (h1 : Z.getMem (a + 8#64) = e.2) :
    EAt Z a e := by
  simp only [EAt, Layouts.E.c0, Layouts.E.c1]
  exact ⟨by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact h0, h1⟩

/-- **`E`s appended**: the old ones kept, the new ones at their places. -/
theorem elist_app {P : Word} {es fs : List (Word × Word)} (h : EListAt M P es)
    (hk : Keeps M Z P (16 * es.length)) (hw : P.toNat + 16 * (es.length + fs.length) < 2 ^ 64)
    (hnew : ∀ j (hj : j < fs.length), EAt Z (P + BitVec.ofNat 64 (16 * (es.length + j))) fs[j]) :
    EListAt Z P (es ++ fs) := by
  have h' := h.keep (by simpa [Layouts.E.byteSize] using hk)
  refine ⟨by simp only [Layouts.E.byteSize, List.length_append]; omega, fun k hk' => ?_⟩
  simp only [List.length_append] at hk'
  by_cases hlt : k < es.length
  · rw [List.getElem_append_left hlt]; exact h'.2 k hlt
  · rw [List.getElem_append_right (by omega)]
    have := hnew (k - es.length) (by omega)
    rwa [show es.length + (k - es.length) = k by omega] at this

theorem evec_keep {h : Word} {xs : List E} (hv : EVecF M h xs) (hl : vecLen Z h = vecLen M h)
    (hp : vecPtr Z h = vecPtr M h) (hk : Keeps M Z (vecPtr M h) (16 * xs.length)) : EVecF Z h xs :=
  ⟨by rw [hl]; exact hv.1, by rw [hp]; exact hv.2.keep (by simpa [Layouts.E.byteSize] using hk)⟩

theorem evec_push {h : Word} {xs : List E} {x : E} (hv : EVecF M h xs) (hl : (vecLen Z h).toNat = xs.length + 1)
    (hp : vecPtr Z h = vecPtr M h) (hk : Keeps M Z (vecPtr M h) (16 * xs.length))
    (hw : (vecPtr M h).toNat + 16 * (xs.length + 1) < 2 ^ 64)
    (hx : EAt Z (vecPtr M h + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs x)) : EVecF Z h (xs ++ [x]) := by
  refine ⟨by rw [hl, List.length_append]; rfl, ?_⟩
  rw [hp, List.map_append]
  refine elist_app hv.2 (by simpa using hk) (by simpa using hw) fun j hj => ?_
  simp only [List.length_map, List.map_cons, List.map_nil, List.length_singleton] at hj ⊢
  obtain rfl : j = 0 := by omega
  simpa using hx

theorem rvec_keep {h : Word} {rs : List FoldRound} (hv : RVecF M h rs) (hl : vecLen Z h = vecLen M h)
    (hp : vecPtr Z h = vecPtr M h) (hk : Keeps M Z (vecPtr M h) (32 * rs.length)) : RVecF Z h rs :=
  ⟨by rw [hl]; exact hv.1, by
    rw [hp]; exact hv.2.keep (by rw [foldWords_length]; simpa [Layouts.E.byteSize, ← Nat.mul_assoc] using hk)⟩

theorem rvec_push {h : Word} {rs : List FoldRound} {x : FoldRound} (hv : RVecF M h rs)
    (hl : (vecLen Z h).toNat = rs.length + 1) (hp : vecPtr Z h = vecPtr M h)
    (hk : Keeps M Z (vecPtr M h) (32 * rs.length)) (hw : (vecPtr M h).toNat + 32 * (rs.length + 1) < 2 ^ 64)
    (ha : EAt Z (vecPtr M h + BitVec.ofNat 64 (32 * rs.length)) (Model.limbs x.alpha))
    (hb : EAt Z (vecPtr M h + BitVec.ofNat 64 (32 * rs.length + 16)) (Model.limbs x.beta)) :
    RVecF Z h (rs ++ [x]) := by
  refine ⟨by rw [hl, List.length_append]; rfl, ?_⟩
  rw [hp, foldWords_append]
  refine elist_app hv.2 (by rw [foldWords_length, ← Nat.mul_assoc]; exact hk)
    (by simp only [foldWords_length, List.length_cons, List.length_nil]; omega) fun j hj => ?_
  simp only [List.length_cons, List.length_nil] at hj
  rw [foldWords_length]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa [Nat.mul_add, ← Nat.mul_assoc] using ha
  · simpa [Nat.mul_add, ← Nat.mul_assoc] using hb

/-! ## The glued claims and the root -/

/-- **A glued weight kept** by a memory agreeing on its 80 bytes and its buffers, `NEXT` the same; its buffers the
    same. -/
theorem gw_keep {a : Word} {w : Model.GluedWeightRust} (h : GluedWeightEvaluate.GluedWeightAt env M a w)
    (hn : env.next Z = env.next M) (ha : a.toNat + 80 < 2 ^ 64)
    (hk : ∀ b, InRange a 80 b ∨ WFoot M a w b → Z.getMem b = M.getMem b) :
    GluedWeightEvaluate.GluedWeightAt env Z a w ∧ ∀ b, WFoot Z a w b ↔ WFoot M a w b := by
  have hw : ∀ c, c + 8 ≤ 80 → Z.getMem (a + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c) := fun c hc =>
    hk _ (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
  have hv : ∀ c, c + 24 ≤ 80 → Keeps M Z (a + BitVec.ofNat 64 c) Layouts.Vec.byteSize := fun c hc b hb =>
    hk _ (.inl ⟨by have := hb.1; rw [toNat_add_ofNat (by omega)] at this; omega,
      by have := hb.2; rw [toNat_add_ofNat (by omega)] at this; simp only [Layouts.Vec.byteSize] at this; omega⟩)
  have hva : ∀ c, c + 24 ≤ 80 → (a + BitVec.ofNat 64 c).toNat + Layouts.Vec.byteSize < 2 ^ 64 := fun c hc => by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  have hpt : ∀ c, c + 24 ≤ 80 → vecPtr Z (a + BitVec.ofNat 64 c) = vecPtr M (a + BitVec.ofNat 64 c) :=
    fun c hc => by
      have e : (a + BitVec.ofNat 64 c).toNat = a.toNat + c := toNat_add_ofNat (by omega)
      have e8 : (a + BitVec.ofNat 64 c + BitVec.ofNat 64 Layouts.Vec.ptr).toNat = a.toNat + c + 8 := by
        rw [toNat_add_ofNat (by simp only [Layouts.Vec.ptr]; omega), e]
      exact hv c hc _ ⟨by rw [e8, e]; omega, by rw [e8, e]; simp only [Layouts.Vec.byteSize]; omega⟩
  cases w with
  | ood point =>
    obtain ⟨ht, ptr, cap, hvc, hl⟩ := h
    simp only [Layouts.GluedWeight.tagOffset, Layouts.GluedWeight.Ood.f0] at ht hvc hpt ⊢
    refine ⟨⟨by rw [hw 0 (by decide)]; exact ht, ptr, cap, hvc.keep (hva 8 (by decide)) (hv 8 (by decide))
      fun e => e.keep fun b hb => hk b (.inr ?_), by unfold Env.Live at hl ⊢; rw [hn]; exact hl⟩, fun b => ?_⟩
    · simp only [WFoot, Layouts.GluedWeight.Ood.f0]
      rw [hvc.ptr_eq]; simpa [Layouts.E.byteSize] using hb
    · simp only [WFoot, Layouts.GluedWeight.Ood.f0]; rw [hpt 8 (by decide)]
  | queries ml qs qw =>
    obtain ⟨ht, ⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := h
    simp only [Layouts.GluedWeight.Queries.message_log, Layouts.GluedWeight.Queries.queries,
      Layouts.GluedWeight.Queries.query_weights] at ht v1 v2 hpt ⊢
    refine ⟨⟨by rw [hw 48 (by decide)]; exact ht,
      ⟨p1, c1, v1.keep (hva 0 (by decide)) (hv 0 (by decide)) fun e => e.keep fun b hb => hk b (.inr (.inl ?_)),
        by unfold Env.Live at l1 ⊢; rw [hn]; exact l1⟩,
      ⟨p2, c2, v2.keep (hva 24 (by decide)) (hv 24 (by decide)) fun e => e.keep fun b hb => hk b (.inr (.inr ?_)),
        by unfold Env.Live at l2 ⊢; rw [hn]; exact l2⟩⟩, fun b => ?_⟩
    · simp only [Layouts.GluedWeight.Queries.queries]; rw [v1.ptr_eq]; exact hb
    · simp only [Layouts.GluedWeight.Queries.query_weights]
      rw [v2.ptr_eq]; simpa [Layouts.E.byteSize] using hb
    · simp only [WFoot, Layouts.GluedWeight.Queries.queries, Layouts.GluedWeight.Queries.query_weights]
      rw [hpt 0 (by decide), hpt 24 (by decide)]

/-- A weight's buffers lie below `NEXT`. -/
theorem wfoot_lt {a b : Word} {w : Model.GluedWeightRust} (h : GluedWeightEvaluate.GluedWeightAt env M a w)
    (hb : WFoot M a w b) : b.toNat < (env.next M).toNat := by
  cases w with
  | ood point =>
    obtain ⟨-, ptr, cap, hv, hl⟩ := h
    unfold WFoot InRange at hb; unfold Env.Live at hl
    rw [hv.ptr_eq] at hb; simp only [Layouts.E.byteSize] at hl; omega
  | queries ml qs qw =>
    obtain ⟨-, ⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := h
    unfold WFoot InRange at hb; unfold Env.Live at l1 l2
    rw [v1.ptr_eq, v2.ptr_eq] at hb; simp only [Layouts.E.byteSize] at l2; omega

/-- The headers' words `WG` reads: `alphas`' and the rounds' capacity and pointer, `glued`'s three. -/
def WgHdr (c : Word) : Prop :=
  c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551320#64 ∨
    c = 18446744073709551328#64 ∨ c = 18446744073709551336#64 ∨ c = 18446744073709551344#64 ∨
    c = 18446744073709551352#64

/-- **`WG` kept** by a memory agreeing on the headers it reads, on the heap below `NEXT` outside `alphas`' and the
    rounds' buffers, and on the root's 32 bytes, `NEXT` the same. -/
theorem wg_keep {top root : Word} {gs : List Model.GluedClaimRust} {rt : List (BitVec 8)}
    (h : WG env top root gs rt M) (hn : env.next Z = env.next M)
    (hh : ∀ c, WgHdr c → Z.getMem (top + c) = M.getMem (top + c))
    (hgn : gs.length ≠ 0 → (vecPtr M (hG top)).toNat + 80 * gs.length ≤ (env.next M).toNat)
    (hk : ∀ b : Word, ¬ InRange (vecPtr M (hA top)) (16 * (vecCap M (hA top)).toNat) b →
      ¬ InRange (vecPtr M (hR top)) (32 * (vecCap M (hR top)).toNat) b → b.toNat < (env.next M).toNat →
      Z.getMem b = M.getMem b)
    (hroot : ∀ b : Word, root.toNat ≤ b.toNat → b.toNat < root.toNat + 32 → Z.getMem b = M.getMem b)
    (hra : root.toNat % 8 = 0) : WG env top root gs rt Z := by
  obtain ⟨g1, g2, g3, g4⟩ := wg_get h
  have hN := (env.next M).isLt
  obtain ⟨-, -, cAZ, pAZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Z
  obtain ⟨-, -, cAM, pAM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cRZ, pRZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Z
  obtain ⟨-, -, cRM, pRM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, cGZ, pGZ, lGZ⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Z
  obtain ⟨-, -, cGM, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at pAZ pAM pRZ pRM pGZ pGM lGZ lGM
  have cA : vecCap Z (hA top) = vecCap M (hA top) := by
    rw [cAZ, cAM]; exact hh _ (by unfold WgHdr; decide)
  have pA : vecPtr Z (hA top) = vecPtr M (hA top) := by
    rw [pAZ, pAM]; exact hh _ (by unfold WgHdr; decide)
  have cR : vecCap Z (hR top) = vecCap M (hR top) := by
    rw [cRZ, cRM]; exact hh _ (by unfold WgHdr; decide)
  have pR : vecPtr Z (hR top) = vecPtr M (hR top) := by
    rw [pRZ, pRM]; exact hh _ (by unfold WgHdr; decide)
  have pG : vecPtr Z (hG top) = vecPtr M (hG top) := by
    rw [pGZ, pGM]; exact hh _ (by unfold WgHdr; decide)
  have lG : vecLen Z (hG top) = vecLen M (hG top) := by
    rw [lGZ, lGM]; exact hh _ (by unfold WgHdr; decide)
  have cG : vecCap Z (hG top) = vecCap M (hG top) := by
    rw [cGZ, cGM]; exact hh _ (by unfold WgHdr; decide)
  clear cAZ cAM pAZ pAM cRZ cRM pRZ pRM cGZ cGM pGZ pGM lGZ lGM
  have ea : ∀ j, j < gs.length →
      (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr M (hG top)).toNat + 80 * j := fun j hj =>
    toNat_add_ofNat (by have := hgn (by omega); omega)
  have hkj : ∀ j (hj : j < gs.length) (b : Word), InRange (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) 80 b ∨
      WFoot M (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) gs[j].weight b → Z.getMem b = M.getMem b :=
    fun j hj b hb => hk b (g2 j hj b hb) (g3 j hj b hb) (by
      rcases hb with hb | hb
      · unfold InRange at hb; rw [ea j hj] at hb; have := hgn (by omega); omega
      · exact wfoot_lt (g1.2 j hj).2.2 hb)
  have hgw : ∀ j (hj : j < gs.length), GluedWeightEvaluate.GluedWeightAt env Z
      (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) gs[j].weight ∧
      ∀ b, WFoot Z (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) gs[j].weight b ↔
        WFoot M (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) gs[j].weight b := fun j hj =>
    gw_keep (g1.2 j hj).2.2 hn (by rw [ea j hj]; have := hgn (by omega); omega) (hkj j hj)
  apply wg_of
  · refine ⟨by rw [lG]; exact g1.1, fun j hj => ?_⟩
    rw [pG]
    obtain ⟨hs, hf, -⟩ := g1.2 j hj
    have e := ea j hj
    have := hgn (by omega)
    have e56 : (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 Layouts.GluedClaim.scalar).toNat =
        (vecPtr M (hG top)).toNat + 80 * j + 56 := by
      rw [toNat_add_ofNat (by simp only [Layouts.GluedClaim.scalar]; omega), e]
    have e72 : (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 Layouts.GluedClaim.fold_start).toNat =
        (vecPtr M (hG top)).toNat + 80 * j + 72 := by
      rw [toNat_add_ofNat (by simp only [Layouts.GluedClaim.fold_start]; omega), e]
    have hs' := hs.keep (m' := Z) (by rw [e56]; simp only [Layouts.E.byteSize]; omega) fun b hb => hkj j hj b
      (.inl (by simp only [InRange, Layouts.E.byteSize] at hb ⊢; rw [e56] at hb; rw [e]; omega))
    refine ⟨hs', ?_, (hgw j hj).1⟩
    rw [hkj j hj _ (.inl (by simp only [InRange]; rw [e72, e]; omega))]; exact hf
  · intro j hj b hb
    rw [pA, cA]
    rw [pG] at hb
    exact g2 j hj b (by rcases hb with hb | hb; exact .inl hb; exact .inr ((hgw j hj).2 b |>.1 hb))
  · intro j hj b hb
    rw [pR, cR]
    rw [pG] at hb
    exact g3 j hj b (by rcases hb with hb | hb; exact .inl hb; exact .inr ((hgw j hj).2 b |>.1 hb))
  · obtain ⟨hl, hw, hby⟩ := g4
    simp only [Layouts.Digest.byteSize] at hl
    refine ⟨hl, hw, fun k hk' => ?_⟩
    rw [getByte_congr (hroot _ ?_ ?_)]; exact hby k hk'
    all_goals rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
  · exact gOwn_keep (wg_own h) pG cG fun j hj b hb => ((hgw j hj).2 b).1 hb
  · exact wg_small h

/-! ## The pushes -/

/-- **The challenge pushed onto `alphas`** (steps 222 to 230): its two words stored at `ptr + 16 len` (the buffer
    has room) and the length raised give `alphas` `al ++ [alpha]`; the rounds, their buffers apart, `WG`, the rates,
    the run, the products' scratch words and the rate kept. -/
theorem f_push {ret top : Word} {regs : Reg → Word} {m M Z : MachineState} {lv r : Nat} {v1 v2 w : Word}
    {cfg : Model.WhirConfigRust} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {al : List E}
    {rs : List FoldRound} {alpha : E} {t0 : Model.TState}
    (hS : SM env ret top regs m lv r M) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hlt : vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64))
    (hw : w = vecLen M (top + 18446744073709551296#64) + 1#64)
    (hZ : Z = ((M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2).setMem (top + 18446744073709551312#64) w)
    (h1 : v1 = (Model.limbs alpha).1) (h2 : v2 = (Model.limbs alpha).2)
    (hd : RdF env top regs cfg lv r s rate rest al rs M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (ht0 : TranscriptAt env m (regs .x10) t0) :
    RdF env top regs cfg lv (r + 1) s rate rest (al ++ [alpha]) rs Z ∧
      (∀ G k, RunAt env M (regs .x10) G k → RunAt env Z (regs .x10) G k) ∧
      Z.getMem (p1Lo top) = M.getMem (p1Lo top) ∧ Z.getMem (p1Hi top) = M.getMem (p1Hi top) ∧
      Z.getMem (rtSlot top) = M.getMem (rtSlot top) := by
  obtain ⟨hpr, hEA, hER, hal, hap, hwg, hRt⟩ := hd
  simp only [VerifyWhirW.hA, VerifyWhirW.hR] at hEA hER hap
  obtain ⟨hr, -, w128, -, -, -, hLv⟩ := hS
  have hlay := env.layout
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  have hnm := hB.1.1.1
  obtain ⟨-, ⟨-, -, hbA, -⟩, hlA⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  obtain ⟨-, ⟨-, -, hbR, -⟩, hlR⟩ := hLv.rV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbR
  obtain ⟨-, ⟨-, -, hbG, -⟩, hlG⟩ := hLv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbG
  have hlt' := BitVec.lt_def.1 hlt
  set n := (vecLen M (top + 18446744073709551296#64)).toNat with hn
  set P := vecPtr M (top + 18446744073709551296#64) with hP
  set C := (vecCap M (top + 18446744073709551296#64)).toNat with hC
  have hPn : P.toNat = (vecPtr M (top + 18446744073709551296#64)).toNat := by rw [hP]
  have hC0 : C ≠ 0 := by omega
  obtain ⟨-, hlive, -⟩ := hbA.resolve_left (by rw [← hC]; exact hC0)
  unfold Env.Live at hlive
  have hfr : (env.next m).toNat ≤ P.toNat := by
    have hf := hLv.aF
    unfold FreshV at hf
    exact hf.resolve_left fun e => hC0 (by rw [hC, e]; rfl)
  have hCR : (vecCap M (top + 18446744073709551344#64)).toNat ≠ 0 := by omega
  obtain ⟨-, hliveR, -⟩ := hbR.resolve_left hCR
  unfold Env.Live at hliveR
  set a := M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) with ha
  have ea : a.toNat = P.toNat + 16 * n := by
    show (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)).toNat = _
    rw [hLv.aP, w128, ← hP, toNat_add_ofNat (by omega)]
  have ea8 : (a + 8#64).toNat = P.toNat + 16 * n + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), ea]
  have e312 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := by tn
  have kZ : ∀ y : Word, (y.toNat < a.toNat ∨ a.toNat + 16 ≤ y.toNat) → y.toNat ≠ top.toNat - 304 →
      Z.getMem y = M.getMem y := fun y hy hy' => by
    rw [hZ, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e312]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551312 →
      Z.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kZ _ (.inr (by rw [e]; omega)) (by rw [e]; omega)
  have hnZ : env.next Z = env.next M := kZ _ (.inr (by omega)) (by omega)
  obtain ⟨-, -, cAZ, pAZ, lAZ⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Z
  obtain ⟨-, -, cAM, pAM, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cRZ, pRZ, lRZ⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Z
  obtain ⟨-, -, cRM, pRM, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  simp only [BitVec.reduceAdd] at pAZ pAM lAZ lAM pRZ pRM lRZ lRM
  have cA : vecCap Z (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64) := by
    rw [cAZ, cAM]; exact kF _ (by decide) (by decide)
  have pA : vecPtr Z (top + 18446744073709551296#64) = vecPtr M (top + 18446744073709551296#64) := by
    rw [pAZ, pAM]; exact kF _ (by decide) (by decide)
  have cR : vecCap Z (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) := by
    rw [cRZ, cRM]; exact kF _ (by decide) (by decide)
  have pR : vecPtr Z (top + 18446744073709551344#64) = vecPtr M (top + 18446744073709551344#64) := by
    rw [pRZ, pRM]; exact kF _ (by decide) (by decide)
  have lR : vecLen Z (top + 18446744073709551344#64) = vecLen M (top + 18446744073709551344#64) := by
    rw [lRZ, lRM]; exact kF _ (by decide) (by decide)
  have lA : vecLen Z (top + 18446744073709551296#64) = w := by rw [lAZ, hZ, MachineState.getMem_setMem_eq]
  have hap' := hap
  unfold ApartV Apart at hap'
  have hlA' : al.length = n := hEA.1.symm
  have hlR' := hER.1
  have hlRc : rs.length ≤ (vecCap M (top + 18446744073709551344#64)).toNat := by rw [← hlR']; exact hlR
  -- the rates, below `alphas`' buffer
  have hRtZ : RtF env top cfg Z := by
    obtain ⟨-, -, cGZ, pGZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Z
    obtain ⟨-, -, cGM, pGM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at pGZ pGM
    have cG : vecCap Z (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
      rw [cGZ, cGM]; exact kF _ (by decide) (by decide)
    have pG : vecPtr Z (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
      rw [pGZ, pGM]; exact kF _ (by decide) (by decide)
    show RtAt _ _ (Z.getMem (rpSlot top)) _ _ _
    rw [show Z.getMem (rpSlot top) = M.getMem (rpSlot top) from kF 18446744073709551024#64 (by decide) (by decide)]
    have hl := rtAt_live hRt
    obtain ⟨bA, -, -⟩ := rtAt_below hRt
    simp only [VerifyWhirW.hA] at bA
    have bA' := bA.resolve_left fun h0 => hC0 (by rw [hC, h0]; rfl)
    refine rtAt_keep hRt (by rw [hnZ]) (fun j hj => kZ _ ?_ ?_) (freshUp_eq cA pA) (freshUp_eq cG pG)
      fun _ => .inl ⟨rfl, freshUp_eq cR pR⟩
    all_goals rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega
  have kH : ∀ b : Word, ¬ InRange P (16 * C) b → b.toNat < (env.next M).toNat → Z.getMem b = M.getMem b :=
    fun b hb hb' => kZ b (by unfold InRange at hb; omega) (by omega)
  refine ⟨⟨hpr, evec_push (h := top + 18446744073709551296#64) hEA ?_ pA ?_ ?_ ?_,
    rvec_keep (h := top + 18446744073709551344#64) hER lR pR ?_,
    by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, hRtZ⟩, fun G k h =>
    runAt_keep h hB hpre hre ht0 (by omega) (fun b hb => kZ b ?_ ?_) hnZ, kF _ (by decide) (by decide),
    kF _ (by decide) (by decide), kF 18446744073709551088#64 (by decide) (by decide)⟩
  · rw [lA, hw]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hlA', Nat.mod_eq_of_lt (by omega)]
  · intro b hb; exact kZ b (.inl (by unfold InRange at hb; rw [ea]; omega)) (by unfold InRange at hb; omega)
  · omega
  · have e : P + BitVec.ofNat 64 (16 * al.length) = a := BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), ea, hlA'])
    rw [e]
    refine eat_of ?_ ?_
    · rw [hZ, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e312]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea8]; omega)), MachineState.getMem_setMem_eq, h1]
    · rw [hZ, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e312]; omega)),
        MachineState.getMem_setMem_eq, h2]
  · intro b hb
    unfold InRange at hb
    refine kH b (fun h => ?_) (by omega)
    unfold InRange at h
    rcases hap' with h0 | h0 | h0
    · exact hC0 (by rw [hC, h0]; rfl)
    · exact hCR (by rw [h0]; rfl)
    · omega
  · show ApartV Z (top + 18446744073709551296#64) 16 (top + 18446744073709551344#64) 32
    unfold ApartV; rw [cA, pA, cR, pR]; exact hap
  · refine wg_keep hwg hnZ (fun c hc => kF c ?_ ?_) (fun hg => ?_) (fun b h1 h2 hb => kH b h1 hb)
      (fun b h1 h2 => kZ b (.inr ?_) ?_) ?_
    · unfold WgHdr at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · unfold WgHdr at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have := (wg_get hwg).1.1
      simp only [VerifyWhirW.hG] at this ⊢
      rcases hbG with h0 | ⟨-, h0, -⟩
      · omega
      · unfold Env.Live at h0; omega
    · have := hpre.2.2.2.2.2.2.1; rw [hre] at this; omega
    · have := hpre.2.2.2.2.2.2.1; rw [hre] at this; omega
    · exact hpre.2.2.2.2.2.1
  · have := env.layout; omega
  · rcases hb with hb | hb
    · omega
    · omega

/-- **The round pushed onto the rounds** (steps 119 to 125): the folded claim's second limb `a` at `sp + 0x138`, the
    round's four words at `ptr + 32 r` (the buffer has room) and the length raised give the rounds
    `rs ++ [⟨alpha, beta⟩]`; `alphas`, the buffers apart, `WG`, the rates, the run and the rate kept. -/
theorem f_six {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat} {a v0 v1 v2 v3 x : Word}
    {cfg : Model.WhirConfigRust} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {al : List E}
    {rs : List FoldRound} {alpha beta : E} {t0 : Model.TState}
    (hLv : LvM env ret top regs m lv M) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hr : r < (vecCap M (top + 18446744073709551344#64)).toNat) (hx : x = BitVec.ofNat 64 r)
    (hlr : vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r)
    (hX : X = (((((M.setMem (top + 18446744073709551224#64) a).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64))
    (h0 : v0 = (Model.limbs alpha).1) (h1 : v1 = (Model.limbs alpha).2) (h2 : v2 = (Model.limbs beta).1)
    (h3 : v3 = (Model.limbs beta).2)
    (hd : RdF env top regs cfg lv (r + 1) s rate rest al rs M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (ht0 : TranscriptAt env m (regs .x10) t0) :
    RdF env top regs cfg lv (r + 1) s rate rest al (rs ++ [⟨alpha, beta⟩]) X ∧
      (∀ G k, RunAt env M (regs .x10) G k → RunAt env X (regs .x10) G k) ∧ X.getMem (c2Slot top) = a ∧
      X.getMem (rtSlot top) = M.getMem (rtSlot top) := by
  obtain ⟨hpr, hEA, hER, hal, hap, hwg, hRt⟩ := hd
  simp only [VerifyWhirW.hA, VerifyWhirW.hR] at hEA hER hap
  subst hx
  have hlay := env.layout
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  have hnm := hB.1.1.1
  obtain ⟨e, -, -, hfr, hl, hc⟩ := VerifyWhirT.rnd_addr hLv hr
  obtain ⟨-, ⟨-, -, hbA, -⟩, hlA⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  obtain ⟨-, ⟨-, -, hbG, -⟩, hlG⟩ := hLv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbG
  have hpq : M.getMem (top + 18446744073709551352#64) = vecPtr M (top + 18446744073709551344#64) := by
    obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
    simp only [BitVec.reduceAdd] at pM; exact pM.symm
  generalize hq : M.getMem (top + 18446744073709551352#64) + BitVec.ofNat 64 r <<< 5 = q at e hX
  have hrs : rs.length = r := by
    rw [← hER.1, hlr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e8 : (q + 8#64).toNat = q.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (q + 16#64).toNat = q.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e24 : (q + 24#64).toNat = q.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e224 : (top + 18446744073709551224#64).toNat = top.toNat - 392 := by tn
  have e360 : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  have kZ : ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 32 ≤ y.toNat) → y.toNat ≠ top.toNat - 392 →
      y.toNat ≠ top.toNat - 256 → X.getMem y = M.getMem y := fun y hy h1 h2 => by
    rw [hX, MachineState.getMem_setMem_ne (fun h => h2 (by subst h; exact e360)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (fun h => h1 (by subst h; exact e224))]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551224 →
      c.toNat ≠ 18446744073709551360 → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e' : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kZ _ (.inr (by rw [e']; omega)) (by rw [e']; omega) (by rw [e']; omega)
  have hnX : env.next X = env.next M := kZ _ (.inr (by omega)) (by omega) (by omega)
  obtain ⟨-, -, cAX, pAX, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cAM, pAM, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cRX, pRX, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, cRM, pRM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  simp only [BitVec.reduceAdd] at pAX pAM lAX lAM pRX pRM lRX
  have cA : vecCap X (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64) := by
    rw [cAX, cAM]; exact kF _ (by decide) (by decide) (by decide)
  have pA : vecPtr X (top + 18446744073709551296#64) = vecPtr M (top + 18446744073709551296#64) := by
    rw [pAX, pAM]; exact kF _ (by decide) (by decide) (by decide)
  have lA : vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
    rw [lAX, lAM]; exact kF _ (by decide) (by decide) (by decide)
  have cR : vecCap X (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) := by
    rw [cRX, cRM]; exact kF _ (by decide) (by decide) (by decide)
  have pR : vecPtr X (top + 18446744073709551344#64) = vecPtr M (top + 18446744073709551344#64) := by
    rw [pRX, pRM]; exact kF _ (by decide) (by decide) (by decide)
  have lR : vecLen X (top + 18446744073709551344#64) = BitVec.ofNat 64 r + 1#64 := by
    rw [lRX, hX, MachineState.getMem_setMem_eq]
  have hap' := hap
  unfold ApartV Apart at hap'
  have hlA' := hEA.1
  have hCR : (vecCap M (top + 18446744073709551344#64)).toNat ≠ 0 := by omega
  have kH : ∀ b : Word, ¬ InRange (vecPtr M (top + 18446744073709551344#64))
      (32 * (vecCap M (top + 18446744073709551344#64)).toNat) b → b.toNat < (env.next M).toNat →
      X.getMem b = M.getMem b := fun b hb hb' => kZ b (by unfold InRange at hb; omega) (by omega) (by omega)
  have eq0 : vecPtr M (top + 18446744073709551344#64) + BitVec.ofNat 64 (32 * rs.length) = q :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e, hrs])
  have eq16 : vecPtr M (top + 18446744073709551344#64) + BitVec.ofNat 64 (32 * rs.length + 16) = q + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e16, e, hrs]; omega)
  have eq24 : q + 16#64 + 8#64 = q + 24#64 := BitVec.eq_of_toNat_eq (by
    rw [e24, BitVec.toNat_add, e16, BitVec.toNat_ofNat]; omega)
  -- the rates, below the rounds' buffer
  have hRtX : RtF env top cfg X := by
    obtain ⟨-, -, cGX, pGX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
    obtain ⟨-, -, cGM, pGM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at pGX pGM
    have cG : vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
      rw [cGX, cGM]; exact kF _ (by decide) (by decide) (by decide)
    have pG : vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
      rw [pGX, pGM]; exact kF _ (by decide) (by decide) (by decide)
    show RtAt _ _ (X.getMem (rpSlot top)) _ _ _
    rw [show X.getMem (rpSlot top) = M.getMem (rpSlot top) from
      kF 18446744073709551024#64 (by decide) (by decide) (by decide)]
    have hl := rtAt_live hRt
    obtain ⟨-, -, bR⟩ := rtAt_below hRt
    have bR' := (bR rfl).resolve_left fun h0 => hCR (by simp only [VerifyWhirW.hR] at h0; rw [h0]; rfl)
    simp only [VerifyWhirW.hR] at bR'
    refine rtAt_keep hRt (by rw [hnX]) (fun j hj => kZ _ ?_ ?_ ?_) (freshUp_eq cA pA) (freshUp_eq cG pG)
      fun _ => .inl ⟨rfl, freshUp_eq cR pR⟩
    all_goals rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega
  refine ⟨⟨hpr, evec_keep (h := top + 18446744073709551296#64) hEA lA pA ?_,
    rvec_push (h := top + 18446744073709551344#64) hER ?_ pR ?_ ?_ ?_ ?_, hal, ?_, ?_, hRtX⟩,
    fun G k h => runAt_keep h hB hpre hre ht0 (by omega) (fun b hb => kZ b ?_ ?_ ?_) hnX, ?_,
    kF 18446744073709551088#64 (by decide) (by decide) (by decide)⟩
  · intro b hb
    unfold InRange at hb
    refine kH b (fun h => ?_) ?_
    · unfold InRange at h
      rcases hap' with h0 | h0 | h0
      · rw [h0] at hlA; simp at hlA; omega
      · exact hCR (by rw [h0]; rfl)
      · omega
    · rcases hbA with h0 | ⟨-, h0, -⟩
      · omega
      · unfold Env.Live at h0; omega
  · rw [lR, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrs]; omega
  · intro b hb; unfold InRange at hb; exact kZ b (.inl (by rw [e]; omega)) (by omega) (by omega)
  · omega
  · rw [eq0]
    refine eat_of ?_ ?_
    · rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e360]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq, h0]
    · rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e360]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, e8]; omega)),
        MachineState.getMem_setMem_eq, h1]
  · rw [eq16]
    refine eat_of ?_ ?_
    · rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e360, e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24, e16]; omega)),
        MachineState.getMem_setMem_eq, h2]
    · rw [eq24, hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e360, e24]; omega)),
        MachineState.getMem_setMem_eq, h3]
  · show ApartV X (top + 18446744073709551296#64) 16 (top + 18446744073709551344#64) 32
    unfold ApartV; rw [cA, pA, cR, pR]; exact hap
  · refine wg_keep hwg hnX (fun c hc => kF c ?_ ?_ ?_) (fun hg => ?_) (fun b h1 h2 hb => kH b h2 hb)
      (fun b h1 h2 => kZ b (.inr ?_) ?_ ?_) ?_
    · unfold WgHdr at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · unfold WgHdr at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · unfold WgHdr at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have := (wg_get hwg).1.1
      simp only [VerifyWhirW.hG] at this ⊢
      rcases hbG with h0 | ⟨-, h0, -⟩
      · omega
      · unfold Env.Live at h0; omega
    · have := hpre.2.2.2.2.2.2.1; rw [hre] at this; omega
    · have := hpre.2.2.2.2.2.2.1; rw [hre] at this; omega
    · have := hpre.2.2.2.2.2.2.1; rw [hre] at this; omega
    · exact hpre.2.2.2.2.2.1
  · rcases hb with hb | hb <;> omega
  · rcases hb with hb | hb <;> omega
  · rcases hb with hb | hb <;> omega
  show X.getMem (top + 18446744073709551224#64) = a
  rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e360, e224]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24, e224]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, e224]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, e224]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e224]; omega)), MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Whir.VerifyWhirW
