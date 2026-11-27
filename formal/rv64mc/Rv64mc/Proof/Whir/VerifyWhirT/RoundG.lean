/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundG

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, fifth part (template steps 213 to 221,
  program counters 426 to 444): `alphas` grown by `RawVec<E>::grow_one` when full and its new pointer cached at
  `sp + 0x100` (`sm_grow`), so that it has room for the round's challenge. `lvm_mk` rebuilds `LvM` from the level's
  words, `glued`'s header and buffer, and the two other vectors' facts given at the new memory.

  ## Main results

  * `lvm_mk`, `sm_grow`, `ga_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundM

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)

/-- **`LvM` from its vectors**: the level's words (`[top - 600, top - 448)`), `glued`'s header and buffer kept,
    `BaseM`, `NEXT` no lower, and `alphas`' and the rounds' facts given at the new memory. -/
theorem lvm_mk {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (hL : LvM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : 704 ≤ top.toNat)
    (hw : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 448 → X.getMem a = M.getMem a)
    (g0 : X.getMem (top + 18446744073709551320#64) = M.getMem (top + 18446744073709551320#64))
    (g8 : X.getMem (top + (18446744073709551320#64 + 8#64)) = M.getMem (top + (18446744073709551320#64 + 8#64)))
    (g16 : X.getMem (top + (18446744073709551320#64 + 16#64)) = M.getMem (top + (18446744073709551320#64 + 16#64)))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b)
    (aV : VecT env X (top + 18446744073709551296#64) 16)
    (aP : X.getMem (top + 18446744073709551168#64) = vecPtr X (top + 18446744073709551296#64))
    (aF : FreshV env m X (top + 18446744073709551296#64))
    (ag : ApartV X (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80)
    (rV : VecT env X (top + 18446744073709551344#64) 32) (rF : FreshV env m X (top + 18446744073709551344#64))
    (rg : ApartV X (top + 18446744073709551344#64) 32 (top + 18446744073709551320#64) 80) :
    LvM env ret top regs m lv X := by
  have kw : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551168 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hw _ (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨-, -, cG, pG, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cX, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  have kc : vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
    rw [cX, cG, g0]
  have kp : vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
    rw [pX, pG, g8]
  refine ⟨hB, ?_, aV, aP, aF, gluedT_keep hL.g hn g0 g8 g16 hg, by unfold FreshV; rw [kc, kp]; exact hL.gF, ag,
    rV, rF, rg⟩
  have w := hL.w
  unfold LvW at w ⊢
  rw [kw 18446744073709551152#64 (by decide) (by decide), kw 18446744073709551016#64 (by decide) (by decide),
    kw 18446744073709551112#64 (by decide) (by decide), kw 18446744073709551040#64 (by decide) (by decide),
    kw 18446744073709551024#64 (by decide) (by decide), kw 18446744073709551104#64 (by decide) (by decide),
    kw 18446744073709551120#64 (by decide) (by decide), kw 18446744073709551096#64 (by decide) (by decide),
    kw 18446744073709551032#64 (by decide) (by decide), kw 18446744073709551160#64 (by decide) (by decide),
    kw 18446744073709551080#64 (by decide) (by decide)]
  exact w

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`SM` across `alphas`' `grow_one`** (step 219) and the store of its new pointer at `sp + 0x100` (step 221):
    `alphas` no longer full. -/
theorem sm_grow {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {out' : Word → Prop} (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htr : top.toNat ≤ (regs .x10).toNat)
    (hro : top.toNat ≤ (regs .x15).toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → a = rvCapAt (top + 18446744073709551296#64) ∨ a = rvPtrAt (top + 18446744073709551296#64))
    (h16 : (M.getMem (rvCapAt (top + 18446744073709551296#64))).toNat + 1 ≤
      (X.getMem (rvCapAt (top + 18446744073709551296#64))).toNat)
    (h17 : env.Fresh M X (X.getMem (rvPtrAt (top + 18446744073709551296#64)))
      ((X.getMem (rvCapAt (top + 18446744073709551296#64))).toNat * Layouts.E.byteSize))
    (hR : RawVecT env X (top + 18446744073709551296#64) Layouts.E.byteSize)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hfull : vecLen M (top + 18446744073709551296#64) = vecCap M (top + 18446744073709551296#64)) :
    SM env ret top regs m lv r ((X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64)))) ∧
      vecLen (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64)))
        (top + 18446744073709551296#64) <
      vecCap (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64)))
        (top + 18446744073709551296#64) ∧
      vecLen (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64)))
        (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
  have hlay := env.layout
  obtain ⟨hr, hlr, w128, w120, w130, ⟨w90, we8⟩, hLv⟩ := h
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨eC, eP, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at eP
  have e296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  have e304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  have e168 : (top + 18446744073709551168#64).toNat = top.toNat - 448 := by tn
  have hout' : ∀ a, out' a → a.toNat = top.toNat - 320 ∨ a.toNat = top.toNat - 312 := fun a ha => by
    rcases hout a ha with rfl | rfl
    · rw [eC]; exact .inl e296
    · rw [eP]; exact .inr e304
  have hT := tr_frame hB hO0 (by tn) (by omega) hf fun a ha => by rcases hout' a ha with h | h <;> omega
  obtain ⟨b1, rd1⟩ := base_call hB hlim htr hro hf hc hs (fun a ha => .inl (by rcases hout' a ha with h | h <;> omega))
    hk hT.1 hT.2
  obtain ⟨b2, n2⟩ := base_slot b1 hO0 hlim hnx (a := top + 18446744073709551168#64)
    (v := X.getMem (top + 18446744073709551304#64)) (by tn) (by tn)
  have kY : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 320 → a.toNat ≠ top.toNat - 312 →
      a.toNat ≠ top.toNat - 448 →
      (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64))).getMem a = M.getMem a :=
    fun a h1 h2 h3 h4 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; exact h4))]
      exact rd1 a h1 fun ho => by rcases hout' a ho with h | h <;> omega
  have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551296 →
      c.toNat ≠ 18446744073709551304 → c.toNat ≠ 18446744073709551168 →
      (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64))).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 h3 h4 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have kX : ∀ a : Word, a ≠ top + 18446744073709551168#64 →
      (X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64))).getMem a = X.getMem a :=
    fun a h => MachineState.getMem_setMem_ne h
  set Y := X.setMem (top + 18446744073709551168#64) (X.getMem (top + 18446744073709551304#64)) with hY
  have hnY : env.next Y = env.next X := n2
  have hnMY : (env.next M).toNat ≤ (env.next Y).toNat := by rw [hnY]; exact hf.1
  have nA : top + 18446744073709551296#64 ≠ top + 18446744073709551168#64 :=
    Tactic.ne_of_toNat (by rw [e296, e168]; omega)
  have nP : top + 18446744073709551304#64 ≠ top + 18446744073709551168#64 :=
    Tactic.ne_of_toNat (by rw [e304, e168]; omega)
  obtain ⟨-, -, cY, pY, lY⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
  obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at pY lY lM
  have kcap : vecCap Y (top + 18446744073709551296#64) = X.getMem (top + 18446744073709551296#64) := by
    rw [cY, kX _ nA]
  have kptr : vecPtr Y (top + 18446744073709551296#64) = X.getMem (top + 18446744073709551304#64) := by
    rw [pY, kX _ nP]
  have klen : vecLen Y (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
    rw [lY, lM, kw _ (by decide) (by decide) (by decide) (by decide)]
  rw [eC] at h16
  rw [eC, eP] at h17
  have hlt : (vecLen Y (top + 18446744073709551296#64)).toNat < (vecCap Y (top + 18446744073709551296#64)).toNat := by
    rw [klen, hfull, kcap, cM]; omega
  have hd : ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551344#64) →
      vecCap Y (top + c) = vecCap M (top + c) ∧ vecPtr Y (top + c) = vecPtr M (top + c) ∧
        Y.getMem (top + c) = M.getMem (top + c) ∧ Y.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) ∧
        Y.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := by
    intro c hc
    obtain ⟨-, -, cM', pM', -⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cY', pY', -⟩ := Runtime.SavedT.hdr_at top c Y
    have k0 : Y.getMem (top + c) = M.getMem (top + c) := by
      rcases hc with rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)
    have k8 : Y.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) := by
      rcases hc with rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)
    have k16 : Y.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := by
      rcases hc with rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)
    rw [cY', cM', pY', pM']
    exact ⟨k0, k8, k0, k8, k16⟩
  obtain ⟨cG, pG, g0, g8, g16⟩ := hd _ (.inl rfl)
  obtain ⟨cR, pR, r0, r8, r16⟩ := hd _ (.inr rfl)
  have hgl : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have aV : VecT env Y (top + 18446744073709551296#64) 16 :=
    ⟨hLv.aV.1, hR.keep (by rw [eC]; exact kX _ nA) (by rw [eP]; exact kX _ nP) (by rw [hnY]), by omega⟩
  have aP : Y.getMem (top + 18446744073709551168#64) = vecPtr Y (top + 18446744073709551296#64) := by
    rw [kptr, hY, MachineState.getMem_setMem_eq]
  have aF : FreshV env m Y (top + 18446744073709551296#64) := by
    unfold FreshV; rw [kptr]; exact .inr (by have := h17.1; omega)
  have ag : ApartV Y (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80 := by
    unfold ApartV Apart; rw [cG, pG, kptr]
    rcases hgl with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (by have := h17.1; omega)))
  have hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → Y.getMem b = M.getMem b := fun b h1 h2 => by
    have hb : b.toNat < (env.next M).toNat := by
      rcases hgl with h | h
      · rw [h] at h2; simp at h2; omega
      · omega
    rw [kX _ (Tactic.ne_of_toNat (by rw [e168]; omega))]
    exact glued_rd hLv hO0 (by omega) hf (fun a ha => .inl (by rcases hout' a ha with h | h <;> omega)) b h1 h2
  have hL' := lvm_mk hLv b2 hnMY (by omega) (fun a h1 h2 => kY a ((Nat.sub_le_sub_left (by decide) _).trans h1)
    (Nat.ne_of_lt (h2.trans_le (Nat.sub_le_sub_left (by decide) _)))
    (Nat.ne_of_lt (h2.trans_le (Nat.sub_le_sub_left (by decide) _))) (Nat.ne_of_lt h2)) g0 g8
    g16 hg aV aP aF ag (vecT_of3 hLv.rV hnMY r0 r8 r16) (by unfold FreshV; rw [cR, pR]; exact hLv.rF)
    (by unfold ApartV; rw [cR, pR, cG, pG]; exact hLv.rg)
  refine ⟨⟨by rw [cR]; exact hr, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, hL'⟩, hlt, klen⟩
  · obtain ⟨-, -, -, -, lR⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Y
    obtain ⟨-, -, -, -, lR'⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
    rw [lR, r16, ← lR']; exact hlr
  · rw [kw _ (by decide) (by decide) (by decide) (by decide), klen]; exact w128
  · rw [kw _ (by decide) (by decide) (by decide) (by decide), cR]; exact w120
  · rw [kw _ (by decide) (by decide) (by decide) (by decide), klen]; exact w130
  · rw [kw _ (by decide) (by decide) (by decide) (by decide)]; exact w90
  · rw [cR, kw _ (by decide) (by decide) (by decide) (by decide)]; exact we8

open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)

set_option rv_sym.heap true in
/-- **`alphas` made room for** (steps 213 to 221): `grow_one` when full, then step 222 with `alphas` below its
    capacity and `x27` its length. -/
theorem ga_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need)
    (hgo : GrowOneSpecT env Layouts.E.byteAlign Layouts.E.byteSize p L.rawVecE_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hok : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ R .x27 = vecLen M (top + 18446744073709551296#64) ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
      SM env ret top regs m lv r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ SM env ret top regs m lv r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hS⟩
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
  have hX := PLift.up hS
  clear hS
  rv_symT hp stop [444] with [hL, hlim] using [hgo]
  all_goals
    have hS := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    obtain ⟨-, ⟨-, -, hb, hb'⟩, hl⟩ := hS.2.2.2.2.2.2.aV
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    simp only [BitVec.reduceAdd] at lM
    have w130 := hS.2.2.2.2.1
  · refine hok _ _ ⟨rfl, w130, ?_, hS⟩
    rw [w130] at hc
    have := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [cM] at hl ⊢
    rw [BitVec.lt_def]; exact Nat.lt_of_le_of_ne hl this
  all_goals try rw [show Layouts.E.byteSize = 16 from rfl]
  · exact hb.imp id fun ⟨_, h, _⟩ => h
  · exact hb'
  · exact hb
  · exact hb'
  · obtain ⟨S', hlt, kl⟩ := sm_grow hS hO0 hlim htr hro hnx hret1_14 hret1_23 hret1_15 (fun a ha => by
      simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha) hret1_16 hret1_17
      ⟨hret1_19, hret1_20, hret1_21, hret1_22⟩ keep1_1 (by rw [← w130, cM]; exact hc)
    exact hok _ _ ⟨rfl, by rw [kl]; exact w130, hlt, S'⟩

end Rv64mc.Proof.Whir.VerifyWhirT
