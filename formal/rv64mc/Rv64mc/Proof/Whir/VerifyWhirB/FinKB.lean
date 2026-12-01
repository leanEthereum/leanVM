/-
  Rv64mc.Proof.Whir.VerifyWhirB.FinKB

  The final level past its query loop in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 757 to 823, `VerifyWhirT.f10_ok` to `f14_ok`): `vec![None; mu]` (`FeW`), `sumcheck` (`ScW`), the
  two `concat`s (`CcW`, the second's `slice_index_fail` dead since `folds[0] = 6 ≤ log_n`), `evaluate_basis`
  (`EbW`), each paid from `finT` in order (`fK1`, `fK2`, `fC1`, `fC2`, `mleN mu`), then the glued loop's head or past
  it with `GBud` at no claim evaluated.

  ## Main definitions

  * `CatPreB`, `EbPreB`

  ## Main results

  * `fvb_keepK`, `fdb_keep`, `chb_keep`, `rb_stx`, `fin_sum`, `cat_bud`, `live_of_vecTK`
  * `f10_okB`, `f11_okB`, `f12_okB`, `f13_okB`, `f14_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirB.MidA

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ConcatSliceET (SliceT lenSum)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM CInv K1Inv K2Inv Fc1Inv Fc2Inv GLInv Fc3Inv fin_slot fin_call fr_out
  tr_frame hdrs_keep fr_toNat_f fr_store ownSlice_mono)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A frame word `top + c` of `[top - 600, top - 248)` read through a memory agreeing there. -/
theorem fw_keep {top c : Word} {M X : MachineState} (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (h1 : 18446744073709551016 ≤ c.toNat) (h2 : c.toNat < 18446744073709551368) :
    X.getMem (top + c) = M.getMem (top + c) := by
  have e := fr_toNat_f (c := c) hlim (by omega)
  exact hk _ (by omega) (by omega)

/-- **The final level's values kept** by a memory agreeing on the frame words of `[top - 600, top - 248)`. -/
theorem fvb_keepK {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (hlim : 704 ≤ top.toNat)
    (h : FVB top regs lv M)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a) :
    FVB top regs lv X := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [fw_keep hlim hk (by decide) (by decide)]; exact h1,
    by rw [len_keep (fw_keep hlim hk (by decide) (by decide))]; exact h2,
    by rw [len_keep (fw_keep hlim hk (by decide) (by decide))]; exact h3,
    by rw [len_keep (fw_keep hlim hk (by decide) (by decide))]; exact h4⟩

/-- **The folded scalars kept** by a memory agreeing on `[top - 600, top - 248)`, `NEXT` no lower. -/
theorem fdb_keep {env : Env} {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState}
    (hlim : 704 ≤ top.toNat) (h : FdB env top regs lv M (M.getMem (top + 18446744073709551184#64)))
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) := by
  obtain ⟨h1, h2⟩ := h
  rw [fw_keep hlim hk (c := 18446744073709551184#64) (by decide) (by decide)]
  exact ⟨by rw [fw_keep hlim hk (by decide) (by decide)]; exact h1, by omega⟩

/-- **The challenges kept** by a memory agreeing on their length word, `NEXT` no lower. -/
theorem chb_keep {env : Env} {top p : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState}
    (h : ChB env top regs lv M p)
    (hk : X.getMem (top + 18446744073709551000#64) = M.getMem (top + 18446744073709551000#64))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : ChB env top regs lv X p := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [hk]; exact h1, by omega⟩

/-- Two slices' lengths. -/
theorem lenSum2 (X : MachineState) (a : Word) :
    lenSum X a 2 = (X.getMem (a + 8#64)).toNat + (X.getMem (a + 24#64)).toNat := by
  simp [lenSum]

/-- **Two slices' `concat` budget** at their lengths' sum. -/
theorem cat_bud {R : Reg → Word} {X : MachineState} {L : Nat} (h2 : (R .x12).toNat = 2)
    (hL : (X.getMem (R .x11 + 8#64)).toNat + (X.getMem (R .x11 + 24#64)).toNat = L) :
    Runtime.ConcatSliceEB.csBudget R X = catN L :=
  catN_eq h2 (by rw [← hL]; exact lenSum2 X (R .x11))

/-- The challenges' buffer live: a vector of `E`s of positive length, `NEXT` no lower. -/
theorem live_of_vecTK {env : Env} {M X : MachineState} {a : Word} (h : VecT env M a 16)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (h0 : 0 < (vecLen M a).toNat) :
    (vecPtr M a).toNat + 16 * (vecLen M a).toNat ≤ (env.next X).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb
    have := Nat.mul_le_mul_left 16 hl
    omega

/-- The no-abort `evaluate_basis`' precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def EbPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  EvaluateBasisB.PreB env regs m

/-- The no-abort `concat`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CatPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ConcatSliceEB.PreB env regs m

/-- **`RB` across a store into the stack** outside the level's frame words: below `top - 600`, in the scratch
    `[top - 440, top - 320)`, or at or above `top - 248`. -/
theorem rb_stx {env : Env} {top fp b v : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hs : env.stackLimit.toNat ≤ b.toNat) (hbt : b.toNat < top.toNat)
    (hb : b.toNat + 600 < top.toNat ∨ (top.toNat - 440 ≤ b.toNat ∧ b.toNat < top.toNat - 320) ∨
      top.toNat ≤ b.toNat + 248) :
    RB env top regs fp N0 lv a k (M.setMem b v) := by
  refine rb_frame h hG (fr_store (top := top) (Env.Frame.refl hnx) hs hbt) (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack hs]) (by omega) ?_
  intro c h1 h2 h3
  have hne : c.toNat ≠ b.toNat := by omega
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hne)

/-- **The final level's split of `log_n`**: the alphas before it, its fold and the `mu ≥ 2` variables left. -/
theorem fin_sum {env : Env} {ret top fp : Word} {regs : Reg → Word} {m M : MachineState} {N0 lv a k : Nat}
    (hF : FinM env ret top regs m lv M) (hRB : RB env top regs fp N0 lv a k M) :
    aOf (LOf regs) lv + FOf (LOf regs) lv + muOf regs lv = LOf regs ∧ 2 ≤ muOf regs lv := by
  have hl := (xl_get hRB.1).2.2.1
  have h16 := (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).1
  have := fold_sum hl h16
  exact ⟨by unfold muOf; omega, fin_mu hl h16⟩

/-- The first fold is `6`. -/
theorem fOf_zero (L : Nat) : FOf L 0 = 6 := by
  unfold FOf foldsOf; simp

set_option hygiene false in
/-- A frame word read through stores at other frame words. -/
local macro "rdS" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
    MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **`vec![None; mu]` with no abort** (steps 757 to 762): `None` stored at `sp + 0x1c8`, `from_elem` into
    `sp + 0x228` within `feoN mu`, to `FK1B`. -/
theorem f10_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (hfe : FeW env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, FK1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FCB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, hS, h130, hF⟩, hRB, hgr, hVF, h25, hFd⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hG := hF.1.g.1
  have hfit : (env.next M).toNat + feoN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (feoN (muOf regs lv) + fK1 regs m lv) ≤ _ at hb
    generalize fK1 regs m lv = K at hb
    generalize feoN (muOf regs lv) = S at hb ⊢
    omega
  have hmu : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := hVF.1
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro h25 (And.intro hFd hG))))))))
  clear hF hS h130 hB hRB hgr hVF h25 hFd hG
  rv_symT hp stop [1526] with [hL, hlim] using [hfe]
  · unfold Fits
    rw [Env.next_setMem_stack (by tn),
      feoN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)]
    exact hfit
  obtain ⟨hF, hS, h130, hRB, hgr, hVF, h25, hFd, hG⟩ := hX.down
  have hlay := env.layout
  obtain ⟨hF0, n0⟩ := fin_slot (a := top + 18446744073709551368#64) (v := 0#64) hF hO0 hlim (by tn) (by tn)
    (.inr (.inr (.inr (by tn))))
  have V1 : VecT env m1 (top + 18446744073709551464#64) 24 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hF0.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, k2, rd⟩ := fin_call hF0 hO0 hlim htr hro hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have e1368 : (top + 18446744073709551368#64).toNat + 248 = top.toNat := by tn
  have kM : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => (rd a h1 h2).trans (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    kM a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := kM (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := kM (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := kM (top + 18446744073709551216#64) (by omega) (by omega)
  have hn1 := hret1_24
  rw [feoN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)] at hn1
  have hn2 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rw [n0] at this; exact this
  have R0 := rb_stx (b := top + 18446744073709551368#64) (v := 0#64) hRB hG hlim hnM (by tn) (by tn)
    (.inr (.inr (by omega)))
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK1 regs m lv) m1 := by
    refine rb_frame R0 hF0.1.g.1 hret1_14 (fun b hb => by have := hout b hb; omega) ?_ (by omega)
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    rw [n0]
    change _ ≤ _ + (feoN (muOf regs lv) + fK1 regs m lv)
    generalize fK1 regs m lv = K
    generalize feoN (muOf regs lv) = S at hn1 ⊢
    omega
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => kM a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  have g1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [k2 (regs .x10) (by omega) (fun ha => by have := hout _ ha; omega),
      get_slot_hi (by decide) (by omega) htr]
    exact hgr
  apply hok
  exact ⟨⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1⟩, R1, g1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn2, by rw [hret1_22]; exact hmu⟩

set_option rv_sym.heap true in
/-- **`sumcheck` with no abort** (steps 763 to 772) into `sp + 0x1e8`, `eq_factors` the vector at `sp + 0x228` of
    `mu` elements, within `scN mu`, to `FK2B`. -/
theorem f11_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 704 + needS ≤ need) (hsc : ScW env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, FK2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FK1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, hS, h130, hF, hV⟩, hRB, hgr, hVF, h25, hFd, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hG := hF.1.g.1
  have hfit : (env.next M).toNat + scN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (scN (muOf regs lv) + fK2 regs m lv) ≤ _ at hb
    generalize fK2 regs m lv = K at hb
    generalize scN (muOf regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  have heq := VerifyWhirT.eq_of_vecT hV hnM hW
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
  rw [pS, lS, show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide,
    show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at heq
  have hmu : (M.getMem (top + 18446744073709551480#64)).toNat = muOf regs lv := by
    rw [lS, show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at hlen
    exact hlen
  rv_introT h2
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hRB (And.intro hVF (And.intro h25
    (And.intro hFd hG)))))))
  clear hF hS h130 hV hRB hVF h25 hFd hG
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr' hsp hgr
  rv_symT hp stop [1546] with [hL, hlim] using [hsc]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hgr
  · rw [scN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    exact hfit
  obtain ⟨hF, hS, h130, hRB, hVF, h25, hFd, hG⟩ := hX.down
  have hlay := env.layout
  rw [hx8] at hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
  rw [hx8] at hret1_24 hret1_26 hret1_29 keep1_1
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_33 hret1_15
    (fun a ha => VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  have hn1 := hret1_32
  rw [scN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hn1
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK2 regs m lv) m1 := by
    refine rb_frame hRB hG hret1_14 (fun b hb => ?_) ?_ (by omega)
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    · rcases VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 hb with h | h
      · omega
      · simp only [InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h; omega
    · change _ ≤ _ + (scN (muOf regs lv) + fK2 regs m lv)
      generalize fK2 regs m lv = K
      generalize scN (muOf regs lv) = S at hn1 ⊢
      omega
  obtain ⟨-, -, -, -, lC⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m1
  rw [show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at lC
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  apply hok
  exact ⟨⟨rfl, hx8, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, fun h => (hret1_30 h).1⟩, R1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hret1_14.1,
    fun h => by rw [← lC, (hret1_30 h).2]; exact hmu⟩

set_option rv_sym.heap true in
/-- **The point with no abort** (steps 773 to 793): `sumcheck`'s `Err` and the unchecked transcript to the exit,
    else `alphas` (`A + F`) and the challenges (`mu`) concatenated into `sp + 0x228` within `catN log_n`, the
    challenges' length spilled at `sp + 0x58`, to `Fc1B`. -/
theorem f12_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need) (hcat : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fc1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FK2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, X⟩ := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPreB env)
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m) SretVecOut := by
    unfold CatPreB; exact hcat
  rintro R M ⟨⟨h2, h8, hS, h130, hF, hV⟩, hRB, hVF, h25, hFd, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hT5 := hB.2.1.2.1
  have hsum := fin_sum hF hRB
  have hA : (M.getMem (top + 18446744073709551216#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
    rw [h130]; exact hRB.2.1
  have hfit : (env.next M).toNat + catN (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (catN (LOf regs) + fC1 regs m lv) ≤ _ at hb
    generalize fC1 regs m lv = K at hb
    generalize catN (LOf regs) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hV (And.intro hRB (And.intro hVF
    (And.intro h25 (And.intro hFd hlen))))))))
  clear hF hS h130 hV hB hRB hVF h25 hFd hlen
  rv_symT hp stop [1250, 1588] with [hL, hlim] using [hcat']
  all_goals
    obtain ⟨hF, hS, h130, hV, hRB, hVF, h25, hFd, hlen⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    have hV' := hV hc_1
    have hmuC := hlen hc_1
    obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
      (v := M.getMem (top + 18446744073709551304#64)) hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
      (v := M.getMem (top + 18446744073709551216#64)) hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
      (v := M.getMem (top + 18446744073709551408#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551000#64)
      (v := M.getMem (top + 18446744073709551416#64)) hs3 hO0 hlim (by tn) (by tn) (.inl (by tn))
    obtain ⟨hs5, n5⟩ := fin_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (top + 18446744073709551416#64)) hs4 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨-, -, -, pA, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    obtain ⟨-, -, -, pC, lC⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [show (18446744073709551296#64 : Word) + 8#64 = 18446744073709551304#64 by decide] at pA
    rw [show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide] at pC
    rw [show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at lC
    have hLs : (M.getMem (top + 18446744073709551216#64)).toNat + (M.getMem (top + 18446744073709551416#64)).toNat =
        LOf regs := by rw [hA, hmuC]; exact hsum.1
  · unfold CatPreB Runtime.ConcatSliceEB.PreB
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatSliceET.PreT
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
      have htl := hW.top_le
      have a464 : (top + 18446744073709551464#64).toNat + 152 = top.toNat := by tn
      have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
      have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
      refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
        ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk => ?_⟩
      have hX5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551400#64)
          (M.getMem (top + 18446744073709551304#64))).setMem (top + 18446744073709551408#64)
          (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709551416#64)
          (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551000#64)
          (M.getMem (top + 18446744073709551416#64))).setMem (top + 18446744073709551424#64)
          (M.getMem (top + 18446744073709551416#64)))).toNat := by rw [n5, n4, n3, n2, n1]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA' := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hF.1.aV (Nat.le_refl _) hnM
          hX5 hW
        rw [pA, ← h130] at hA'
        exact hA'
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
            rw [BitVec.add_assoc]; rfl,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA' := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hV' (Nat.le_refl _) hnM hX5 hW
        rw [pC, lC] at hA'
        exact hA'
    · unfold Fits
      rw [cat_bud (L := LOf regs) ?_ ?_, n5, n4, n3, n2, n1]
      · exact hfit
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rdS; exact hLs
  have V1 : VecT env m1 (top + 18446744073709551464#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hs5.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hs5 hO0 hlim htr hro hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have e1408 : (top + 18446744073709551408#64).toNat + 208 = top.toNat := by tn
  have e1416 : (top + 18446744073709551416#64).toNat + 200 = top.toNat := by tn
  have e1424 : (top + 18446744073709551424#64).toNat + 192 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at k1000 k1184 k1192
  have hSC := VerifyWhirT.sliceE_of_vecT hV' hnM
  rw [pC, lC] at hSC
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a := by
    intro a h1 h2
    rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    all_goals omega
  have hn5 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1; rw [n5, n4, n3, n2, n1] at this; exact this
  have hn1 := hret1_24
  rw [cat_bud (L := LOf regs) ?_ ?_] at hn1
  rotate_left
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rdS; exact hLs
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC1 regs m lv) m1 := by
    refine rb_frame (k := fK2 regs m lv) ?_ hs5.1.g.1 hret1_14 (fun b hb => by have := hout b hb; omega) ?_
      (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    · refine rb_stx (rb_stx (rb_stx (rb_stx (rb_stx hRB hF.1.g.1 hlim hnM ?_ ?_ ?_) hs1.1.g.1 hlim
        (by rw [n1]; exact hnM) ?_ ?_ ?_) hs2.1.g.1 hlim (by rw [n2, n1]; exact hnM) ?_ ?_ ?_) hs3.1.g.1 hlim
        (by rw [n3, n2, n1]; exact hnM) ?_ ?_ ?_) hs4.1.g.1 hlim (by rw [n4, n3, n2, n1]; exact hnM) ?_ ?_ ?_
      all_goals omega
    · rw [n5, n4, n3, n2, n1]
      change _ ≤ _ + (catN (LOf regs) + fC1 regs m lv)
      generalize fC1 regs m lv = K
      generalize catN (LOf regs) = S at hn1 ⊢
      omega
  have h0 : 0 < (vecLen M (top + 18446744073709551400#64)).toNat := by rw [lC, hmuC]; omega
  have hlv := live_of_vecTK hV' hn5 h0
  rw [pC, lC, hmuC] at hlv
  have hl1 := hret1_22
  simp only [show (2#64 : Word).toNat = 2 from rfl, lenSum2] at hl1
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
    MachineState.getMem_setMem_eq] at hl1
  apply hok
  exact ⟨⟨rfl, by rw [k1000]; exact hSC, by rw [k1184, k1192]; exact hS, hF1, V1⟩, R1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn5, ⟨by rw [k1000]; exact hmuC, hlv⟩,
    by rw [hl1]; exact hLs⟩

set_option rv_sym.heap true in
/-- **The reordered point with no abort** (steps 794 to 810): `folds[0] = 6` at most the point's `log_n` (the
    `slice_index_fail` dead), the second `concat` within `catN log_n`, to `Fc2B`. -/
theorem f13_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needF : Nat} (hnC : 704 + needC ≤ need) (hnF : 704 + needF ≤ need)
    (hcat : CcW env p L.concat.idx needC) (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, Fc2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fc1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, X⟩ := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPreB env)
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m) SretVecOut := by
    unfold CatPreB; exact hcat
  rintro R M ⟨⟨h2, hC, hS, hF, hV⟩, hRB, hVF, h25, hFd, hCh, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  obtain ⟨-, hcnt, -, hfw, hfa, -⟩ := hF.1.w
  have hf0 := VerifyWhirT.idx8 (j := 0) hfw hfa (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt) hW
  simp only [show (BitVec.ofNat 64 0 <<< 3 : Word) = 0#64 from rfl, BitVec.add_zero] at hf0
  have h6 : M.getMem (M.getMem (top + 18446744073709551040#64)) = 6#64 := by
    have hl := (xl_get hRB.1).2.2.1
    have := xb_folds hRB.2.2 0 (by omega)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, fOf_zero] at this
    rw [(xl_get hRB.1).1]
    exact this
  have h16L : 16 ≤ LOf regs := (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).1
  obtain ⟨-, -, -, pP, lP⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
  rw [show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide] at pP
  rw [show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at lP
  have hL19 : (M.getMem (top + 18446744073709551480#64)).toNat = LOf regs := by rw [← lP]; exact hlen
  have hLs : (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64))).toNat +
      (M.getMem (M.getMem (top + 18446744073709551040#64))).toNat = LOf regs := by
    rw [h6, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hL19, show (6#64 : Word).toNat = 6 from rfl]; omega))]
    simp only [show (6#64 : Word).toNat = 6 from rfl]
    omega
  have hfit : (env.next M).toNat + catN (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (catN (LOf regs) + fC2 regs m lv) ≤ _ at hb
    generalize fC2 regs m lv = K at hb
    generalize catN (LOf regs) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hV (And.intro hRB (And.intro hVF
    (And.intro h25 (And.intro hFd (And.intro hCh hlen)))))))))
  clear hF hS hC hV hB hRB hVF h25 hFd hCh hlen
  rv_symT hp stop [1622] with [hL, hlim] using [hcat', hsif]
  · intro _ _ _ _ _ _
    exfalso
    rw [h6] at hc
    have := BitVec.lt_def.1 hc
    rw [hL19, show (6#64 : Word).toNat = 6 from rfl] at this
    omega
  all_goals
    obtain ⟨hF, hS, hC, hV, hRB, hVF, h25, hFd, hCh, hlen⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hk : (M.getMem (M.getMem (top + 18446744073709551040#64))).toNat ≤
        (vecLen M (top + 18446744073709551464#64)).toNat := by
      rw [lP]; exact BitVec.le_def.1 hc
    obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
      (v := M.getMem (top + 18446744073709551472#64) + M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)
      hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
      (v := M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))
      hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
      (v := M.getMem (top + 18446744073709551472#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (M.getMem (top + 18446744073709551040#64))) hs3 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inr (by tn))))
  · unfold CatPreB Runtime.ConcatSliceEB.PreB
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatSliceET.PreT
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
      have htl := hW.top_le
      have a368 : (top + 18446744073709551368#64).toNat + 248 = top.toNat := by tn
      have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
      have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
      refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
        ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk' => ?_⟩
      have hX4 : (env.next M).toNat ≤ (env.next ((((M.setMem (top + 18446744073709551400#64)
          (M.getMem (top + 18446744073709551472#64) +
            M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
          (top + 18446744073709551408#64)
          (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
          (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
          (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64))))).toNat := by
        rw [n4, n3, n2, n1]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA := VerifyWhirT.sliceT_drop_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
        rw [pP, lP] at hA
        exact hA
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
            rw [BitVec.add_assoc]; rfl,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
        rw [pP] at hA
        exact hA
    · unfold Fits
      rw [cat_bud (L := LOf regs) ?_ ?_, n4, n3, n2, n1]
      · exact hfit
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rdS; exact hLs
  have V2 : VecT env m2 (top + 18446744073709551368#64) 16 :=
    ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551368#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hs4.1.base hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hs4 hO0 hlim htr hro hret2_14 hret2_25 hret2_15 (fun a ha => .inl (hout a ha))
    keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have e1408 : (top + 18446744073709551408#64).toNat + 208 = top.toNat := by tn
  have e1416 : (top + 18446744073709551416#64).toNat + 200 = top.toNat := by tn
  have e1424 : (top + 18446744073709551424#64).toNat + 192 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  simp (disch := decide) only [getMem_setMem_off] at k1000 k1184 k1192
  have hO := OwnSlice.of_bufT (top := top + 18446744073709550912#64)
    (n := (vecLen M (top + 18446744073709551464#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
  rw [show M.getMem (rvPtrAt (top + 18446744073709551464#64)) = vecPtr M (top + 18446744073709551464#64) from rfl,
    pP, lP] at hO
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by
    have := hret2_14.1; rw [n4, n3, n2, n1] at this; exact this
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m2.getMem a = M.getMem a := by
    intro a h1 h2
    rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    all_goals omega
  have hn1 := hret2_24
  rw [cat_bud (L := LOf regs) ?_ ?_] at hn1
  rotate_left
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rdS; exact hLs
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC2 regs m lv) m2 := by
    refine rb_frame (k := fC1 regs m lv) ?_ hs4.1.g.1 hret2_14 (fun b hb => by have := hout b hb; omega) ?_
      (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    · refine rb_stx (rb_stx (rb_stx (rb_stx hRB hF.1.g.1 hlim hnM ?_ ?_ ?_) hs1.1.g.1 hlim
        (by rw [n1]; exact hnM) ?_ ?_ ?_) hs2.1.g.1 hlim (by rw [n2, n1]; exact hnM) ?_ ?_ ?_) hs3.1.g.1 hlim
        (by rw [n3, n2, n1]; exact hnM) ?_ ?_ ?_
      all_goals omega
    · rw [n4, n3, n2, n1]
      change _ ≤ _ + (catN (LOf regs) + fC2 regs m lv)
      generalize fC2 regs m lv = K
      generalize catN (LOf regs) = S at hn1 ⊢
      omega
  have hl2 := hret2_22
  simp only [show (2#64 : Word).toNat = 2 from rfl, lenSum2] at hl2
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
    MachineState.getMem_setMem_eq] at hl2
  apply hok
  exact ⟨⟨rfl, by rw [k1000]; exact hC, ownSlice_mono hO hn2, by rw [k1184, k1192]; exact hS, hF1, V2⟩, R1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn2, chb_keep hCh k1000 hn2, hL19,
    by rw [hl2]; exact hLs⟩

set_option rv_sym.heap true in
/-- **`evaluate_basis` with no abort** (steps 811 to 823): the captures' claims fit the reordered point of `log_n`
    (`sc_base`), within `ebN n log_n`; then past the glued loop (`Fc3B`) when `glued` is empty, else the glued loop's
    head with every claim left (`GLB`, `GBud` at no claim evaluated). -/
theorem f14_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 704 + needB ≤ need) (heb : EbW env p L.closure1.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hlp : ∀ R X n, GLB env ret top regs m lv n ((vecLen X (top + 18446744073709551320#64)).toNat - n) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, Fc3B env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fc2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, X⟩ := by
  have heb' : HoldsT env p L.closure1.idx needB (EbPreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m) := by
    unfold EbPreB; exact heb
  rintro R M ⟨⟨h2, hC, hO, hS, hF, hV⟩, hRB, hVF, h25, hFd, hCh, h19, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  obtain ⟨-, k8, hsc⟩ := sc_base hB hpre hre hnx (by omega) hCB.sc
  have hfit : (env.next M).toNat + ebN (nOf regs m) (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv)) ≤ _ at hb
    generalize mleN (muOf regs lv) = K at hb
    generalize ebN (nOf regs m) (LOf regs) = S at hb ⊢
    omega
  obtain ⟨-, -, -, pQ, lQ⟩ := Runtime.SavedT.hdr_at top 18446744073709551368#64 M
  rw [show (18446744073709551368#64 : Word) + 8#64 = 18446744073709551376#64 by decide] at pQ
  rw [show (18446744073709551368#64 : Word) + 16#64 = 18446744073709551384#64 by decide] at lQ
  have hL12 : (M.getMem (top + 18446744073709551384#64)).toNat = LOf regs := by rw [← lQ]; exact hlen
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hV (And.intro hRB
    (And.intro hVF (And.intro h25 (And.intro hFd (And.intro hCh h19))))))))))
  clear hF hS hC hO hV hB hRB hVF h25 hFd hCh h19
  rv_symT hp stop [1648, 1698] with [hL, hlim] using [heb']
  all_goals
    obtain ⟨hF, hS, hC, hO, hV, hRB, hVF, h25, hFd, hCh, h19⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hsp : (top + 18446744073709550912#64).toNat ≤ top.toNat := by tn
  · unfold EbPreB EvaluateBasisB.PreB
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false]
    have hx16 : M.getMem (top + 18446744073709551032#64) = regs .x16 := hF.1.w.2.2.2.2.2.2.2.2.2.2.1
    rw [hx16]
    refine ⟨?_, ?_, ?_⟩
    · unfold EvaluateBasisT.PreT
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
        VerifyWhirT.base_cap (top' := top + 18446744073709550912#64) hB hP.down hre (le_trans hn0 hnM) (by omega)
          hsp
      have hO2 := OwnSlice.of_bufT (top := top + 18446744073709550912#64)
        (n := (vecLen M (top + 18446744073709551368#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
      rw [show M.getMem (rvPtrAt (top + 18446744073709551368#64)) = vecPtr M (top + 18446744073709551368#64) from
        rfl, pQ, lQ] at hO2
      exact ⟨c1, c2, c3, hO2, c4, c5, c6, c7, c8, c9⟩
    · rw [k8, hL12]; exact hsc
    · unfold Fits
      rw [ebN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [k8])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hL12)]
      exact hfit
  all_goals
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_17 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
    have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
      fun a h1 h2 => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    have hb1 := hret1_16
    rw [ebN_eq (by
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hF.1.w.2.2.2.2.2.2.2.2.2.2.1, k8])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hL12)] at hb1
    have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (mleN (muOf regs lv)) m1 := by
      refine rb_frame hRB hF.1.g.1 hret1_14 (fun _ h => h.elim) ?_ (by omega)
        fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
      change _ ≤ _ + (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv))
      generalize mleN (muOf regs lv) = K
      generalize ebN (nOf regs m) (LOf regs) = S at hb1 ⊢
      omega
    have hXB := R1.2.2
  · apply hpast
    exact ⟨⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩, fvb_keepK (by omega) hVF k6, h25,
      fdb_keep (by omega) hFd k6 hn1, chb_keep hCh k1000 hn1, xb_fit hXB⟩
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    k6 a h1 h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  obtain ⟨-, -, -, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  rw [show (18446744073709551320#64 : Word) + 8#64 = 18446744073709551328#64 by decide] at pGM
  rw [show (18446744073709551320#64 : Word) + 16#64 = 18446744073709551336#64 by decide] at lGM
  have hn0' : 0 < (M.getMem (top + 18446744073709551336#64)).toNat := by
    rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709551336#64)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hc
    · exact h
  apply hlp _ _ (M.getMem (top + 18446744073709551336#64)).toNat
  refine ⟨⟨rfl, hn0', by rw [lG, lGM], VerifyWhirT.mul80 _, ?_, by rw [k1000]; exact hC, ownSlice_mono hO hn1,
    by rw [k1184, k1192]; exact hS, hF1⟩, fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn1,
    chb_keep hCh k1000 hn1, h19, xb_gok hXB, by rw [lG, lGM, Nat.sub_self]; exact gbud_of_xb hXB⟩
  rw [lG, lGM, Nat.sub_self, Nat.mul_zero, pG, pGM]
  exact (BitVec.add_zero (M.getMem (top + 18446744073709551328#64))).symm

end Rv64mc.Proof.Whir.VerifyWhirB
