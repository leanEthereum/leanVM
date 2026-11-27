/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidC

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a3: `next_scalars(fold_count)` (template steps 279 to
  284, program counters 558 to 570) into the slot `sp + 0x1e8`, to `N3`. Also `nm_st` (`NM` and `RdW` across a
  store into the frame outside the words they read) and `sl_of_vecT` (a vector's buffer as a slice).

  ## Main definitions

  * `N3`

  ## Main results

  * `nm_st`, `sl_of_vecT`, `ns3_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidB

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **`NM` and `RdW` across a store** into the frame below the slots at `top + c`, outside the words they read
    (below `sp + 0x68`, in `NX` but neither `sp + 0x90` nor `sp + 0xe8`, or at or above `sp + 0x1c8`). -/
theorem nm_st {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (h : NM env ret top regs m lv M) (hRd : RdW top lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (h1 : 18446744073709550912 ≤ c.toNat)
    (h2 : c.toNat + 112 ≤ 18446744073709551616)
    (hc : c.toNat < 18446744073709551016 ∨ NX c.toNat ∨ 18446744073709551368 ≤ c.toNat)
    (h90 : c.toNat ≠ 18446744073709551056) (he8 : c.toNat ≠ 18446744073709551144) :
    NM env ret top regs m lv (M.setMem (top + c) v) ∧ RdW top lv (M.setMem (top + c) v) ∧
      env.next (M.setMem (top + c) v) = env.next M := by
  have hlay := env.layout
  have hn0 := h.lv.base.1.1.1
  have hnM := h.lv.base.1.1.2.1
  have e := fr_toNat (top := top) h1 (by omega)
  obtain ⟨b1, n1⟩ := base_slot (a := top + c) (v := v) h.lv.base hO0 hlim (le_trans hn0 hnM) (by omega)
    (by omega)
  have kS : ∀ c' : Word, 18446744073709550912 ≤ c'.toNat → c'.toNat ≠ c.toNat →
      (M.setMem (top + c) v).getMem (top + c') = M.getMem (top + c') := fun c' h1' h2' => by
    have e' := fr_toNat (top := top) h1' (by omega)
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨nm_keep_m h b1 (by rw [n1]) (fun c' h1' h2' h3' => kS c' (by omega) fun hh => ?_)
    (glued_st_m h.lv (by omega)), rdw_keep_m hRd (kS _ (by decide) fun hh => h90 hh.symm)
      (kS _ (by decide) fun hh => he8 hh.symm) (kS _ (by decide) fun hh => ?_), n1⟩
  · rw [hh] at h2' h1' h3'; rcases hc with hc | hc | hc
    · omega
    · exact h3' hc
    · omega
  · rw [← hh] at hc; revert hc; decide

/-- A vector's buffer as a slice: empty, or its `s len` bytes in a window, aligned. -/
theorem sl_of_vecT {env : Env} {M : MachineState} {a : Word} {s : Nat} (hs : 0 < s) (h : VecT env M a s)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (vecLen M a).toNat = 0 ∨ InWin env (vecPtr M a) (s * (vecLen M a).toNat) ∧ (vecPtr M a).toNat % 8 = 0 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases Nat.eq_zero_or_pos (vecLen M a).toNat with h0 | hpos
  · exact .inl h0
  refine .inr ?_
  have hb' := hb
  rcases hb with hb | ⟨-, -, ha⟩
  · omega
  refine ⟨?_, ha⟩
  rcases hb'.inWin hnx with h0 | hw
  · have := Nat.mul_pos (show 0 < (vecCap M a).toNat by omega) hs; omega
  · unfold InWin at hw ⊢
    have : s * (vecLen M a).toNat ≤ (vecCap M a).toNat * s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
    omega

/-- **After `next_scalars(fold_count)`** (step 285): `PC`, the transcript `x18`, `RdW`, `NM`, the slot `sp + 0x1e8`
    a vector of `E`s unless `Err`. -/
def N3 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ R .x18 = regs .x10 ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env X (top + 18446744073709551400#64) 16)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`next_scalars(fold_count)`** (steps 279 to 284) into the slot `sp + 0x1e8`. -/
theorem ns3_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, N3 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N2 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 h27))))
  clear hN hRd h26 h22 h27
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4
  rv_symT hp stop [570] with [hL, hlim] using [hns]
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27⟩ := hX.down
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_31 hret1_15 (fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, hret1_30⟩

end Rv64mc.Proof.Whir.VerifyWhirT
