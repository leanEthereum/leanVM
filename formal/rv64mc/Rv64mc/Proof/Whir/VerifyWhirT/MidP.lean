/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidP

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b4: the query's end (template steps 495 to 515,
  program counters 990 to 748 or 1036): the cursors advanced, `fold_row` of the row at `sp + 0x228` (its writes, the
  row's elements, lie in a block allocated in this iteration: `row_out`), `E::mul`, then back to the head at query
  `j + 1` (`QH`) or past the loop (`QE`).

  ## Main results

  * `add_step`, `row_out`, `it_hdr`, `fr_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidO
import Rv64mc.Proof.Whir.FoldRowT
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))


/-- A cursor advanced by one element of `s` bytes. -/
theorem add_step (a : Word) (s j : Nat) :
    a + BitVec.ofNat 64 (s * j) + BitVec.ofNat 64 s = a + BitVec.ofNat 64 (s * (j + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

/-- `fold_row`'s writes, the row's elements, lie in a block allocated in this iteration. -/
theorem row_out {env : Env} {X0 X : MachineState} {c a : Word} (hV : VecT env X c 16)
    (hF : vecCap X c = 0#64 ∨ (env.next X0).toNat ≤ (vecPtr X c).toNat)
    (ha : (vecPtr X c).toNat ≤ a.toNat ∧ a.toNat < (vecPtr X c).toNat + 16 * (vecLen X c).toNat) :
    (env.next X0).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · unfold Env.Live at hlv
    rcases hF with hF | hF
    · rw [hF] at hl; simp only [BitVec.toNat_ofNat] at hl; omega
    · have := Nat.mul_le_mul_left 16 hl; omega

/-- A `Vec` header in the frame outside `QW` read as at the iteration's start. -/
theorem it_hdr {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState} {c : Word}
    (h : IT env ret top regs m X0 X) (h1 : 18446744073709550912 ≤ c.toNat) (h2 : c.toNat + 16 < 2 ^ 64)
    (hq : ∀ k, k ≤ 16 → ¬ QW (c.toNat + k - 18446744073709550912)) :
    vecCap X (top + c) = vecCap X0 (top + c) ∧ vecPtr X (top + c) = vecPtr X0 (top + c) ∧
      vecLen X (top + c) = vecLen X0 (top + c) := by
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
  obtain ⟨-, -, cX0, pX0, lX0⟩ := Runtime.SavedT.hdr_at top c X0
  have e8 : (c + 8#64).toNat = c.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [cX, cX0, pX, pX0, lX, lX0]
  refine ⟨h.2.2.2.2 c h1 (hq 0 (by omega)), h.2.2.2.2 _ (by omega) ?_, h.2.2.2.2 _ (by omega) ?_⟩
  · rw [e8]; exact hq 8 (by omega)
  · rw [e16]; exact hq 16 (by omega)

set_option rv_sym.heap true in
/-- **The query's end** (steps 495 to 515): `fold_row`, `E::mul`, the back edge. -/
theorem fr_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needM : Nat} (hnF : 704 + needF ≤ need) (hnM : 704 + needM ≤ need)
    (hfr : FoldRowT.specT env p L.foldRow.idx needF) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hqe : ∀ R X, QE env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩)
    (hnx : ∀ R X, QH env ret top regs m lv (j + 1) nw wp R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A5 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨h2, h19, h9, h18, h27, h26, h22, h12, hjw, hjg, hD, hI, hV, hF⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hrs := sl_of_vecT (by omega) hD.2.2.2.2.2.2.2.1.lv.rV (le_trans hI.2.2.1 hnM)
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 (And.intro h27 (And.intro h22 h12)))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 hF)))
  clear hD hI h26 hF
  rv_symT hp stop [748, 1036] with [hL, hlim] using [hfr, hmu]
  all_goals
    obtain ⟨hD, hI, h26, hF⟩ := hX.down
    have hlay := env.layout
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hrs
  all_goals
    have I1 := it_call hI hO0 hlim hret1_14 hret1_16 hret1_15 (fun a ha => .inr (row_out hV hF (by
      simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.E.byteSize] using ha))) keep1_1
    have I2 := it_call I1 hO0 hlim hret2_14 hret2_18 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hD2 := qd_keep hD I2
  · obtain ⟨d1, d2, d3, d4, d5, d6, hK, hQ⟩ := hD2
    obtain ⟨-, pR, lR⟩ := it_hdr I2 (c := 18446744073709551344#64) (by decide) (by decide)
      (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
    have k936 := I2.2.2.2.2 18446744073709550936#64 (by decide) (by decide)
    have k1496 := I2.2.2.2.2 18446744073709551496#64 (by decide) (by decide)
    have k1008 := I1.2.2.2.2 18446744073709551008#64 (by decide) (by decide)
    have k928 := I2.2.2.2.2 18446744073709550928#64 (by decide) (by decide)
    have k1504 := I2.2.2.2.2 18446744073709551504#64 (by decide) (by decide)
    have hne : j + 1 ≠ (m2.getMem (top + 18446744073709550928#64)).toNat := fun he => hc (by
      rw [k1008, hD.2.2.2.1, ← k928, ← he, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_step])
    refine hnx _ _ ⟨rfl, rfl, by rw [pR]; exact h26, lR.symm, ?_, ?_, ?_, by omega, by omega,
      by rw [k1504]; omega, d4, d5, d6, hK, hQ⟩
    · rw [k936, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_step]; rfl
    · rw [← add_step]; rfl
    · rw [k1496, ← add_step]; rfl
  · exact hqe _ _ ⟨rfl, rfl, hD2.2.2.2.2.2.2.2⟩

end Rv64mc.Proof.Whir.VerifyWhirT
