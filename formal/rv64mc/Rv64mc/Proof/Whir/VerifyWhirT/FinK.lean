/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinK

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c1, the final level past its checked query loop
  (template steps 757 to 772, program counters 1514 to 1544): `from_elem::<Option<E>>` (`vec![None; mu]`) into
  `sp + 0x228`, then `sumcheck` into `sp + 0x1e8` with that vector as `eq_factors`.

  ## Main definitions

  * `K1Inv`, `K2Inv`

  ## Main results

  * `fr_in`, `fr_out`, `eq_of_vecT`, `f10_ok`, `f11_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinJ
import Rv64mc.Proof.Runtime.FromElemOptT
import Rv64mc.Proof.Transcript.SumcheckT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A word of `n` bytes at the frame offset `c` (`2^64 - 248 ≤ c`), below the slots. -/
theorem fr_in {t s a c n : Nat} (e : s + 2 ^ 64 = t + c) (h1 : 2 ^ 64 - 248 ≤ c) (h2 : c + n + 104 ≤ 2 ^ 64)
    (ha1 : s ≤ a) (ha2 : a < s + n) : t - 248 ≤ a ∧ a + 104 < t := by
  omega

/-- **What a call writing `n` bytes at `top + c`** (`2^64 - 248 ≤ c`, below the slots) writes: frame words of
    `[top - 248, top - 104)`. -/
theorem fr_out {top c a : Word} {n : Nat} (hlim : 704 ≤ top.toNat) (h1 : 2 ^ 64 - 248 ≤ c.toNat)
    (h2 : c.toNat + n + 104 ≤ 2 ^ 64) (ha : InRange (top + c) n a) :
    top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
  fr_in (fr_toNat_f hlim (by omega)) h1 h2 ha.1 ha.2

/-- **After `from_elem`** (step 763): the stack pointer; the folded scalars `SliceE`; `alphas`' length at
    `sp + 0x130`; `FinM`; `sp + 0x228` a vector of 24-byte elements. -/
def K1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M ∧ VecT env M (top + 18446744073709551464#64) 24

set_option rv_sym.heap true in
/-- **`from_elem::<Option<E>>`** (steps 757 to 762): `None` stored at `sp + 0x1c8`, `vec![None; mu]` into
    `sp + 0x228`, to `K1Inv`. -/
theorem f10_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R M, K1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hS, h130, hF⟩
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
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS h130))
  clear hF hS h130 hB
  rv_symT hp stop [1526] with [hL, hlim] using [hfe]
  obtain ⟨hF, hS, h130⟩ := hX.down
  have hlay := env.layout
  obtain ⟨hF0, -⟩ := fin_slot (a := top + 18446744073709551368#64) (v := 0#64) hF hO0 hlim (by tn) (by tn)
    (.inr (.inr (.inr (by tn))))
  have V1 : VecT env m1 (top + 18446744073709551464#64) 24 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hF0.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF0 hO0 hlim htr hro hret1_14 hret1_24 hret1_15 (fun a ha => .inl (hout a ha))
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
  apply hok
  exact ⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1⟩

/-- **After `sumcheck`** (step 773): the stack pointer, the transcript `x8`; the folded scalars `SliceE`; `alphas`'
    length at `sp + 0x130`; `FinM`; the slot `sp + 0x1e8` the challenges, a vector of `E`s, unless `Err`. -/
def K2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x8 = regs .x10 ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M ∧
    (M.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551400#64) 16)

/-- A vector of 24-byte elements as `sumcheck`'s `eq_factors`: empty, or in the statement's windows and aligned. -/
theorem eq_of_vecT {env : Env} {top : Word} {m M : MachineState} {a : Word} (h : VecT env M a 24)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m) :
    vecLen M a = 0#64 ∨ inWindow (vecPtr M a) (24 * (vecLen M a).toNat) = true ∧ (vecPtr M a).toNat % 8 = 0 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  by_cases h0 : (vecLen M a).toNat = 0
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · rcases hb with hb | hb
    · omega
    · refine .inr ⟨?_, hb.2.2⟩
      rcases Runtime.VecReprT.BufT.inWin (.inr hb) hnx with h0' | hw
      · omega
      · exact (inWin_mono hw (by have := Nat.mul_le_mul_right 24 hl; omega)).inWindow hW

set_option rv_sym.heap true in
/-- **`sumcheck`** (steps 763 to 772) into `sp + 0x1e8`, `eq_factors` the vector at `sp + 0x228`, to `K2Inv`. -/
theorem f11_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 704 + needS ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R M, K2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hS, h130, hF, hV⟩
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
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  have heq := eq_of_vecT hV hnM hW
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
  rw [pS, lS, show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide,
    show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at heq
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS h130))
  clear hF hS h130 hV
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr'
  rv_symT hp stop [1546] with [hL, hlim] using [hsc]
  obtain ⟨hF, hS, h130⟩ := hX.down
  have hlay := env.layout
  rw [hx8] at hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
  rw [hx8] at hret1_24 hret1_26 hret1_29 keep1_1
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_31 hret1_15
    (fun a ha => slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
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
  apply hok
  exact ⟨rfl, hx8, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, fun h => (hret1_30 h).1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
