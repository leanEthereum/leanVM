/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinP

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c5, the glued loop of the final level (head step 824,
  program counter 1648; back edge at step 848): per claim, the bound `fold_start <= point.len()` (else
  `slice_index_fail`), `GluedWeight::evaluate` into `sp + 0x1e8` (its `Err` to the exit), `E::mul`, the claim
  cursor and byte count advanced. `Total.loop` over the claims left.

  ## Main definitions

  * `GwPre`

  ## Main results

  * `glued_live`, `dec80`, `inc80`, `f15_ok`, `f16_ok`, `gloop`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinO
import Rv64mc.Proof.Whir.GluedWeightEvaluateT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `GluedWeight::evaluate`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def GwPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  GluedWeightEvaluateT.PreT env regs m

/-- The `n`-th glued claim from the end lies below `NEXT`, with its 80 bytes. -/
theorem glued_live {env : Env} {M : MachineState} {h : Word} {n : Nat} (hg : VecT env M h 80) (hn : 0 < n)
    (hnl : n ≤ (vecLen M h).toNat) :
    (vecPtr M h + BitVec.ofNat 64 (80 * ((vecLen M h).toNat - n))).toNat + 80 ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hg
  have e1 : vecCap M h = M.getMem (rvCapAt h) := rfl
  have e2 : vecPtr M h = M.getMem (rvPtrAt h) := rfl
  rw [← e1, ← e2] at hb
  rcases hb with h0 | ⟨-, b2, -⟩
  · omega
  unfold Env.Live at b2
  have := (env.next M).isLt
  rw [toNat_add_ofNat (by omega)]
  omega

set_option rv_sym.heap true in
/-- **A glued claim evaluated** (steps 824 to 834): its `fold_start` bounded by the point's length (else
    `slice_index_fail`), `GluedWeight::evaluate` with the claim and the point's tail, back to `GLInv` at step 835. -/
theorem f15_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hgw : GluedWeightEvaluateT.specT env p L.evaluate.idx needW)
    (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n : Nat}
    (hok : ∀ R M, GLInv env ret top regs m lv n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GLInv env ret top regs m lv n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, M⟩ := by
  have hgw' : HoldsT env p L.evaluate.idx needW (GwPre env) (fun _ _ _ _ => True)
      (Spec.Whir.SretOut Layouts.ResultE.byteSize) (Stop := AbortStop) := by
    unfold GwPre; exact hgw
  intro R M ⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hG := hF.1.g.2 _ (by omega : (vecLen M (top + 18446744073709551320#64)).toNat - n <
    (vecLen M (top + 18446744073709551320#64)).toNat)
  rw [← h22] at hG
  have hgw := hG.1
  have hga := hG.2.1
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    (And.intro h8 (And.intro h22 hG))))))))
  clear hF hS hC hO hB hn hnl h8 hG h22
  rv_symT hp stop [1670] with [hL, hlim] using [hgw', hsif]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h8, h22, hG⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · unfold GwPre GluedWeightEvaluateT.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    have hgl := glued_live hF.1.g.1 hn hnl
    rw [← h22] at hgl
    have hw := hgw
    unfold InWin at hw
    have hle := BitVec.le_def.1 hc
    have hd := hO.drop hle
    rw [← BitVec.toNat_sub_of_le hc, show (BitVec.ofNat 64 (16 * (M.getMem (R Reg.x22 + 72#64)).toNat) : Word) =
      M.getMem (R Reg.x22 + 72#64) <<< 4 by rw [shl_w]; rfl] at hd
    refine ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, inWin_mono hgw (by decide), hga,
      ⟨.inl (by omega), by omega⟩, hd, fun h => own_lower (hG.2.2.1 h) (by omega), hG.2.2.2⟩
  have hout := fun a (ha : InRange (top + 18446744073709551400#64) Layouts.ResultE.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_16 hret2_15 (fun a ha => .inl (hout a ha))
    keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk' _ (.inr (.inl rfl))
  apply hok
  refine ⟨rfl, hn, by rw [lG]; exact hnl, h8, by rw [pG, lG]; exact h22, by rw [k1000]; exact hC,
    ownSlice_mono hO hret2_14.1, by rw [k1184, k1192]; exact hS, hF1⟩

/-- The byte count decremented by one claim. -/
theorem dec80 {n : Nat} (h : 0 < n) :
    BitVec.ofNat 64 (80 * n) + 18446744073709551536#64 = BitVec.ofNat 64 (80 * (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show (18446744073709551536#64 : Word) = BitVec.ofNat 64 18446744073709551536 from rfl, BitVec.ofNat_add_ofNat,
    show 80 * (k + 1) + 18446744073709551536 = 80 * k + 2 ^ 64 by omega, Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

/-- The claim cursor advanced by one claim. -/
theorem inc80 (a : Nat) : BitVec.ofNat 64 (80 * a) + 80#64 = BitVec.ofNat 64 (80 * (a + 1)) := by
  rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, BitVec.ofNat_add_ofNat, Nat.mul_succ]

set_option rv_sym.heap true in
/-- **A glued claim folded in** (steps 835 to 848): `evaluate`'s `Err` to the exit, `E::mul`, the cursor and the
    byte count advanced, back to the head with one claim fewer or past the loop. -/
theorem f16_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hback : ∀ R M, GLInv env ret top regs m lv (n - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, Fc3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GLInv env ret top regs m lv n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩
  have hB := hF.1.base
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
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    h22))))))
  clear hF hS hC hO hB hn hnl h22
  rv_symT hp stop [1250, 1648, 1698] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h22⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · exact hexit _ _ ⟨rfl, hB⟩
  all_goals
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_18 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  rotate_left
  · apply hpast
    exact ⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  rw [dec80 hn] at hc
  have hn1 : 0 < n - 1 := by
    rcases Nat.eq_zero_or_pos (n - 1) with h | h
    · exact absurd (by rw [h]) hc
    · exact h
  apply hback
  refine ⟨rfl, hn1, by rw [lG]; omega, dec80 hn, ?_, by rw [k1000]; exact hC, ownSlice_mono hO hret1_14.1,
    by rw [k1184, k1192]; exact hS, hF1⟩
  show R Reg.x22 + 80#64 = _
  rw [h22, BitVec.add_assoc, inc80, pG, lG,
    show (vecLen M (top + 18446744073709551320#64)).toNat - (n - 1) =
      (vecLen M (top + 18446744073709551320#64)).toNat - n + 1 by omega]

/-- **The glued loop** (head pc 1648): `Total.loop` over the claims left. -/
theorem gloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF needE : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hgw : GluedWeightEvaluateT.specT env p L.evaluate.idx needW)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, Fc3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M n, GLInv env ret top regs m lv n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, M⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => GLInv env ret top regs m lv n R M)
    fun n R M hI ih => by
      have hn := hI.2.1
      exact f15_ok env p i L hp hL hnW hnF hgw hsif hstop hstk h16 hW hre hpre
        (f16_ok env p i L hp hL hnE hmul (by omega) h16 hW hre hpre hexit
          (fun R' M' h' => ih (n - 1) R' M' (by omega) h') hpast) R M hI
  exact fun R M n h => key n R M h
