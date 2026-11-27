/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidM

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b1: the query loop's head (template steps 374 to 392,
  program counters 748 to 786): past the loop (pc 1036, `QE`) when the rows or the weights are exhausted, else the
  four spills, the loads of the row's slice, the query and its weight (`hd_ok`, to the call at pc 782), and
  `Subspace::at` into `sp + 0x210` (`at_ok`).

  ## Main definitions

  * `QH`: `QL` at query `j`; `B0`, `A1`

  ## Main results

  * `ql_iff`, `win16`, `win8`, `hd_ok`, `at_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidL
import Rv64mc.Proof.Whir.SubspaceAtT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The query loop's head at query `j`**: `QL`'s registers and `QD`. -/
def QH (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x26 = vecPtr X (top + 18446744073709551344#64) ∧ R .x22 = vecLen X (top + 18446744073709551344#64) ∧
    R .x9 = X.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    QD env ret top regs m lv j nw wp X

theorem ql_iff {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {lv : Nat} {R : Reg → Word}
    {X : MachineState} : QL env ret top regs m lv R X ↔ ∃ j nw wp, QH env ret top regs m lv j nw wp R X :=
  Iff.rfl


/-- Element `k` of `n` 16-byte elements in a window: both its words pass the access check, aligned. -/
theorem win16 {env : Env} {top : Word} {m : MachineState} {a : Word} {n k : Nat} (hw : InWin env a (16 * n))
    (ha : a.toNat % 8 = 0) (hk : k < n) (hW : Windows env top m) :
    (inWindow (a + BitVec.ofNat 64 (16 * k)) 8 = true ∧ (a + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0) ∧
      inWindow (a + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true ∧
        (a + BitVec.ofNat 64 (16 * k) + 8#64).toNat % 8 = 0 := by
  have hl := hw.lt
  have hlay := env.layout
  have e : (a + BitVec.ofNat 64 (16 * k)).toNat = a.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e8 : (a + BitVec.ofNat 64 (16 * k) + 8#64).toNat = a.toNat + 16 * k + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), e]
  exact ⟨⟨(hw.sub (w := 8) (by rw [e]; omega) (by rw [e]; omega)).inWindow hW, by rw [e]; omega⟩,
    (hw.sub (w := 8) (by rw [e8]; omega) (by rw [e8]; omega)).inWindow hW, by rw [e8]; omega⟩

/-- Element `k` of `n` words in a window passes the access check, aligned. -/
theorem win8 {env : Env} {top : Word} {m : MachineState} {a : Word} {n k : Nat} (hw : InWin env a (8 * n))
    (ha : a.toNat % 8 = 0) (hk : k < n) (hW : Windows env top m) :
    inWindow (a + BitVec.ofNat 64 (8 * k)) 8 = true ∧ (a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  have hl := hw.lt
  have hlay := env.layout
  have e : (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := toNat_add_ofNat (by omega)
  exact ⟨(hw.sub (w := 8) (by rw [e]; omega) (by rw [e]; omega)).inWindow hW, by rw [e]; omega⟩

/-- **Before `Subspace::at`'s call** (step 391) at query `j` of an iteration from `X0`: the stack pointer, the three
    cursors, the row's slice `(x25, x23)`, the call's two arguments, the rounds' pointer and length, `j` below the
    rows' and weights' counts, `QD` at `X0`, `IT`. -/
def B0 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x10 = top + 18446744073709551440#64 ∧ R .x11 = top + 18446744073709551232#64 ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X

/-- **After `Subspace::at`** (step 393) at query `j` of an iteration from `X0`: `B0`'s cursors, row and rounds, `QD`
    at `X0`, `IT`, the slot `sp + 0x210` a vector of words allocated in this iteration unless it has no capacity. -/
def A1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ VecT env X (top + 18446744073709551440#64) 8 ∧
    (vecCap X (top + 18446744073709551440#64) = 0#64 ∨
      (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551440#64)).toNat)

set_option rv_sym.heap true in
/-- **The query loop's head** (steps 374 to 390): past the loop, or the spills and loads, to `Subspace::at`'s call. -/
theorem hd_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hqe : ∀ R X, QE env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩)
    (hok : ∀ R X, B0 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, QH env ret top regs m lv j nw wp R X0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X0⟩ := by
  rintro R ⟨h2, h19, h26, h22, h9, h18, h27, hD⟩
  have hB := hD.2.2.2.2.2.2.2.1.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 h27)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hD (And.intro h26 h22))
  clear hD h26 h22
  rv_symT hp stop [1036, 782] with [hlim]
  all_goals
    obtain ⟨⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, h26, h22⟩ := hX.down
    have hlay := env.layout
  · exact hqe _ _ ⟨rfl, rfl, hQ⟩
  · exact hqe _ _ ⟨rfl, rfl, hQ⟩
  all_goals
    have hjw : j < nw := by
      refine Nat.lt_of_le_of_ne d2 fun h => hc_1 ?_
      subst h; exact d5.symm
    have hjg : j < (X0.getMem (top + 18446744073709551504#64)).toNat := by
      refine Nat.lt_of_le_of_ne d3 fun h => hc ?_
      rw [d6, ← h]
    obtain ⟨-, -, -, hWS, -, hq, -⟩ := id hQ
    unfold WS at hWS
    unfold InducedWeightT.SliceN at hWS hq
    have hwr : InWin env wp (16 * nw) ∧ wp.toNat % 8 = 0 := by
      rcases w1 with h | ⟨a1, a2, -⟩
      · omega
      · exact ⟨a1, a2⟩
    have hww : InWin env (X0.getMem (top + 18446744073709551496#64))
        (16 * (X0.getMem (top + 18446744073709551504#64)).toNat) ∧
        (X0.getMem (top + 18446744073709551496#64)).toNat % 8 = 0 := by
      rcases hWS with h | h
      · omega
      · exact h
    have hwq : InWin env (X0.getMem (top + 18446744073709550936#64))
        (8 * (X0.getMem (top + 18446744073709550928#64)).toNat) ∧
        (X0.getMem (top + 18446744073709550936#64)).toNat % 8 = 0 := by
      rcases hq with h | h
      · omega
      · exact h
    have L1 := win16 hwr.1 hwr.2 hjw hW
    have L2 := win16 hww.1 hww.2 hjg hW
    have L3 := win8 hwq.1 hwq.2 d1 hW
  · exact L1.1.1
  · exact L1.1.2
  · exact L1.2.1
  · exact L1.2.2
  · exact L3.1
  · exact L3.2
  · exact L2.1.1
  · exact L2.1.2
  · exact L2.2.1
  · exact L2.2.2
  have hwl : (wp + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ (env.next X0).toNat := by
    rcases w1 with h | ⟨a1, -, a3⟩
    · omega
    · unfold Env.Live at a3
      rw [toNat_add_ofNat (by have := a1.lt; omega)]; omega
  have k2 : ∀ a v1 v2 : Word, a.toNat + 8 ≤ (env.next X0).toNat →
      ((X0.setMem (top + 18446744073709551208#64) v1).setMem (top + 18446744073709551192#64) v2).getMem a =
        X0.getMem a := fun a v1 v2 ha => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have e8 : (wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (wp + BitVec.ofNat 64 (16 * j)).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine hok _ _ ⟨rfl, rfl, rfl, rfl, k2 _ _ _ (by omega), k2 _ _ _ (by omega), rfl, rfl, h26, h22, hjw, hjg,
    ⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, ?_⟩
  exact it_st (it_st (it_st (it_st (it_refl hB) hO0 hlim (by decide) (by decide)) hO0 hlim (by decide)
    (by decide)) hO0 hlim (by decide) (by decide)) hO0 hlim (by decide) (by decide)

set_option rv_sym.heap true in
/-- **`Subspace::at`** (steps 391, 392) into `sp + 0x210`, from the subspace at `sp + 0x140`. -/
theorem at_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need)
    (hat : SubspaceAtT.specT env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, A1 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, B0 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨h2, h9, h18, h27, h25, h23, h10, h11, h26, h22, hjw, hjg, hD, hI⟩
  obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hs1 := hN.s1
  have hs2 : VecT env X (top + 18446744073709551232#64 + 24#64) 8 := by rw [BitVec.add_assoc]; exact hN.s2
  clear hN
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 h22)))
  clear hD hI h26 h22
  rv_symT hp stop [786] with [hL, hlim] using [hat]
  all_goals
    obtain ⟨hD, hI, h26, h22⟩ := hX.down
    have hlay := env.layout
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs1.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs2.2.2
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  refine hok _ _ ⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD,
    it_call hI hO0 hlim hret1_14 hret1_24 hret1_15 (fun a ha => .inl ?_) keep1_1,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩
  · simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e440] at ha
    unfold QW; omega
  · have := hI.2.2.1
    rcases hret1_23 with h | h
    · exact .inl h
    · exact .inr (by omega)

end Rv64mc.Proof.Whir.VerifyWhirT
