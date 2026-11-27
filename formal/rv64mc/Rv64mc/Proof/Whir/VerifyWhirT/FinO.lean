/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinO

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c4, the final level after its second `concat` (template
  steps 811 to 823, program counters 1622 to 1646): `evaluate_basis` (the closure's captures and the reordered
  point), then no glued claim (past the glued loop, step 849) or the glued loop's head (step 824).

  ## Main definitions

  * `EbPre`, `GLInv`, `Fc3Inv`

  ## Main results

  * `own_lower`, `mul80`, `f14_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinN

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

/-- `evaluate_basis`' precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def EbPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  EvaluateBasisT.PreT env regs m

/-- An `OwnSlice` for a callee whose stack pointer is no higher. -/
theorem own_lower {env : Env} {m : MachineState} {top top' a : Word} {n : Nat} (h : OwnSlice env m top a n)
    (ht : top'.toNat ≤ top.toNat) : OwnSlice env m top' a n :=
  h.imp_right fun ⟨⟨ho, hl⟩, hw⟩ => ⟨⟨ho.imp_right fun h => Nat.le_trans ht h, hl⟩, hw⟩

/-- `80 x` as the code computes it, `(x << 6) + (x << 4)`. -/
theorem mul80 (x : Word) : x <<< 6 + x <<< 4 = BitVec.ofNat 64 (80 * x.toNat) := by
  rw [shl_w, shl_w, BitVec.ofNat_add_ofNat]
  congr 1
  simp only [Nat.reducePow]
  omega

/-- **The glued loop's head** (step 824), `n > 0` claims left: the stack pointer, the byte count `x8 = 80 n`, the
    claim `x22`, the `n`-th from the end of `glued`'s; the challenges `SliceE`; the point (`x9`, `x19`) `OwnSlice` at
    `sp`; the folded scalars `SliceE`; `FinM`. -/
def GLInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ 0 < n ∧ n ≤ (vecLen M (top + 18446744073709551320#64)).toNat ∧
    R .x8 = BitVec.ofNat 64 (80 * n) ∧
    R .x22 = vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * ((vecLen M (top + 18446744073709551320#64)).toNat - n)) ∧
    SliceE env (R .x23) (M.getMem (top + 18446744073709551000#64)) ∧
    OwnSlice env M (top + 18446744073709550912#64) (R .x9) (R .x19).toNat ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    FinM env ret top regs m lv M

/-- **Past the glued loop** (step 849): the stack pointer; the challenges `SliceE`; the folded scalars `SliceE`;
    `FinM`. -/
def Fc3Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ SliceE env (R .x23) (M.getMem (top + 18446744073709551000#64)) ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    FinM env ret top regs m lv M

set_option rv_sym.heap true in
/-- **`evaluate_basis`** (steps 811 to 823): with the captures (`sp + 0x78`, `base_cap`) and the reordered point
    (`OwnSlice` of the vector at `sp + 0x1c8`), then to `Fc3Inv` when `glued` is empty, else to `GLInv` with every
    claim left. -/
theorem f14_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 704 + needB ≤ need)
    (heb : EvaluateBasisT.specT env p L.closure1.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hlp : ∀ R M n, GLInv env ret top regs m lv n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, Fc3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Fc2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, M⟩ := by
  have heb' : HoldsT env p L.closure1.idx needB (EbPre env) (fun _ _ _ _ => True) (Stop := AbortStop) := by
    unfold EbPre; exact heb
  intro R M ⟨h2, hC, hO, hS, hF, hV⟩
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
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO hV))))
  clear hF hS hC hO hV hB
  rv_symT hp stop [1648, 1698] with [hL, hlim] using [heb']
  all_goals
    obtain ⟨hF, hS, hC, hO, hV⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hsp : (top + 18446744073709550912#64).toNat ≤ top.toNat := by tn
  · unfold EbPre EvaluateBasisT.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    have hx16 : M.getMem (top + 18446744073709551032#64) = regs .x16 := hF.1.w.2.2.2.2.2.2.2.2.2.2.1
    rw [hx16]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
      base_cap (top' := top + 18446744073709550912#64) hB hP.down hre (le_trans hn0 hnM) (by omega) hsp
    obtain ⟨-, -, -, pP, lP⟩ := Runtime.SavedT.hdr_at top 18446744073709551368#64 M
    rw [show (18446744073709551368#64 : Word) + 8#64 = 18446744073709551376#64 by decide] at pP
    rw [show (18446744073709551368#64 : Word) + 16#64 = 18446744073709551384#64 by decide] at lP
    have hO2 := OwnSlice.of_bufT (top := top + 18446744073709550912#64)
      (n := (vecLen M (top + 18446744073709551368#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
    rw [show M.getMem (rvPtrAt (top + 18446744073709551368#64)) = vecPtr M (top + 18446744073709551368#64) from rfl,
      pP, lP] at hO2
    exact ⟨c1, c2, c3, hO2, c4, c5, c6, c7, c8, c9⟩
  all_goals
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_16 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  · apply hpast
    exact ⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  obtain ⟨-, -, -, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  rw [show (18446744073709551320#64 : Word) + 8#64 = 18446744073709551328#64 by decide] at pGM
  rw [show (18446744073709551320#64 : Word) + 16#64 = 18446744073709551336#64 by decide] at lGM
  have hn0' : 0 < (M.getMem (top + 18446744073709551336#64)).toNat := by
    rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709551336#64)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hc
    · exact h
  apply hlp _ _ (M.getMem (top + 18446744073709551336#64)).toNat
  refine ⟨rfl, hn0', by rw [lG, lGM], mul80 _, ?_, by rw [k1000]; exact hC, ownSlice_mono hO hn1,
    by rw [k1184, k1192]; exact hS, hF1⟩
  rw [lG, lGM, Nat.sub_self, Nat.mul_zero, pG, pGM]
  exact (BitVec.add_zero (M.getMem (top + 18446744073709551328#64))).symm
