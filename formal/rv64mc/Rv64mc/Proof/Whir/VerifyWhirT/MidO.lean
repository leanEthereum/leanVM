/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidO

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b3: the row above level `0` (template steps 418 to
  431, program counters 836 to 990): the spill at `sp + 0xb0`, `ext_row` of the opened row `j` into `sp + 0x228`,
  the reloads, to `fold_row`'s setup (`A5`).

  ## Main definitions

  * `A5`: before `fold_row` (step 495)

  ## Main results

  * `row_sw`, `er_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidN
import Rv64mc.Proof.Whir.ExtRowT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Before `fold_row`** (step 495): the stack pointer, the niche `x19`, the cursors, the rounds' pointer (also in
    `x12`) and length, `QD` at `X0`, `IT`, the row at `sp + 0x228` a vector of `E`s allocated in this iteration
    unless it has no capacity. -/
def A5 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    R .x12 = vecPtr X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ VecT env X (top + 18446744073709551464#64) 16 ∧
    (vecCap X (top + 18446744073709551464#64) = 0#64 ∨
      (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)

/-- The row `j` of `WK` as `ext_row` asks it, at any memory with `NEXT` no lower. -/
theorem row_sw {env : Env} {X0 X : MachineState} {wp : Word} {nw j : Nat} (h : WK env X0 wp nw) (hj : j < nw)
    (hn : (env.next X0).toNat ≤ (env.next X).toNat) :
    ExtRowT.SliceW env X (X0.getMem (wp + BitVec.ofNat 64 (16 * j)))
      (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)) := by
  rcases h.2 j hj with h0 | ⟨hl, hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨by unfold Env.Live at hl ⊢; omega, hw, ha⟩

set_option rv_sym.heap true in
/-- **`ext_row`** (steps 418 to 431) of the opened row `j` into `sp + 0x228`. -/
theorem er_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (her : ExtRowT.specT env p L.extRow.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, A5 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsw := row_sw hD.2.2.2.2.2.2.1 hjw hI.2.2.1
  have hR := And.intro h2 (And.intro h25 h23)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    h27))))))
  clear hD hI h26 h22 h9 h18 h27
  rv_symT hp stop [990] with [hL, hlim] using [her]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27⟩ := hX.down
  have hlay := env.layout
  have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine hok _ _ ⟨rfl, rfl, h9, h18, h27, h26, h22, h26, hjw, hjg, hD,
    it_call (it_st hI hO0 hlim (by decide) (by decide)) hO0 hlim hret1_14 hret1_24 hret1_15 (fun a ha => .inl ?_)
      keep1_1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩
  · simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e464] at ha
    unfold QW; omega
  · have := hI.2.2.1
    rcases hret1_23 with h | h
    · exact .inl h
    · exact .inr (by omega)

end Rv64mc.Proof.Whir.VerifyWhirT
