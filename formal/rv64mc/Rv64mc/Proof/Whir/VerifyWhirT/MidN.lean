/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidN

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b2: the query's basis (template steps 393 to 417,
  program counters 786 to 836 or 864): `novel_eval` of the level's coefficients at `Subspace::at`'s vector
  (`ne_ok`), then the bound check of `mu` against that vector's length (`panic_bounds_check`), the load of its
  element `mu`, two `base_mul`s with the spill between them, and the level test (`bm_ok`): to `ext_row` (pc 836) or
  the inline `lanes_of` (pc 864).

  ## Main definitions

  * `A2`, `A3`

  ## Main results

  * `ne_ok`, `bm_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidM
import Rv64mc.Proof.Whir.NovelEvalT
import Rv64mc.Proof.Field.BaseMulT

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

/-- **After `novel_eval`** (step 401): `A1`'s registers, `Subspace::at`'s vector's pointer `x19` and length `x8`
    (read from the slot `sp + 0x210`), `QD` at `X0`, `IT`, the slot a vector of words. -/
def A2 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    R .x19 = X.getMem (top + 18446744073709551448#64) ∧ R .x8 = X.getMem (top + 18446744073709551456#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ VecT env X (top + 18446744073709551440#64) 8

set_option rv_sym.heap true in
/-- **`novel_eval`** (steps 393 to 400) of the coefficients at `sp + 0xa0`, `sp + 0x98` at `Subspace::at`'s
    vector. -/
theorem ne_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (hne : NovelEvalT.specT env p L.novelEval.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, A2 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A1 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, hV, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, hS, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  unfold HS at hS
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 h23))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23
  rv_symT hp stop [802] with [hL, hlim] using [hne]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23⟩ := hX.down
  have hlay := env.layout
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m1.getMem (top + c) = X.getMem (top + c) := fun c hc =>
    keep1_1 _ (Tactic.le_of_toNat (by have := fr_toNat' (top := top) hc (by omega); omega))
  refine hok _ _ ⟨rfl, h9, h18, h27, h25, h23, h26, h22, (kf _ (by decide)).symm, (kf _ (by decide)).symm, hjw, hjg,
    hD, it_call hI hO0 hlim hret1_14 hret1_16 hret1_15 (fun _ h => h.elim) (fun a ha _ => keep1_1 a ha),
    vecT_of3 hV hret1_14.1 (kf _ (by decide)) (kf _ (by decide)) (kf _ (by decide))⟩

/-- **After the basis** (steps 418 and 432): the stack pointer, the cursors, the row's slice, the rounds, `QD` at
    `X0`, `IT`. -/
def A3 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X

set_option rv_sym.heap true in
/-- **The basis element and the two products** (steps 401 to 417). -/
theorem bm_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 704 + needB ≤ need) (hnP : 704 + needP ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, A3 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩)
    (hok0 : ∀ R X, A3 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A2 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨h2, h9, h18, h27, h25, h23, h26, h22, h19, h8, hjw, hjg, hD, hI, hV⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  have hR := And.intro h2 (And.intro h19 h8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 h23))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 hV
  rv_symT hp stop [836, 864] with [hL, hlim] using [hbm, hpb]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23⟩ := hX.down
    have hlay := env.layout
  all_goals
    have hk : (X.getMem (top + 18446744073709551200#64)).toNat < (X.getMem (top + 18446744073709551456#64)).toNat :=
      by first | exact BitVec.lt_def.1 hc | exact BitVec.lt_def.1 hc_1
    have hw : InWin env (X.getMem (top + 18446744073709551448#64))
        (8 * (X.getMem (top + 18446744073709551456#64)).toNat) ∧
        (X.getMem (top + 18446744073709551448#64)).toNat % 8 = 0 := by
      rcases hsl with h | h
      · omega
      · exact h
    have LW := win8 hw.1 hw.2 hk hW
    rw [shl_m, show 2 ^ 3 = 8 from rfl] at *
  · exact LW.1
  · exact LW.2
  all_goals
    first | refine hok _ _ ?_ | refine hok0 _ _ ?_
    exact ⟨rfl, h9, h18, h27, h25, h23,
      h26, h22, hjw, hjg, hD, it_call (it_st (it_call hI hO0 hlim hret2_14 hret2_17 hret2_15 (fun _ h => h.elim)
        (fun a ha _ => keep2_1 a ha)) hO0 hlim (by decide) (by decide)) hO0 hlim hret3_14 hret3_17 hret3_15
        (fun _ h => h.elim) (fun a ha _ => keep3_1 a ha)⟩

end Rv64mc.Proof.Whir.VerifyWhirT
