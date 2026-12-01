/-
  Rv64mc.Proof.Whir.DeriveConfigB.Parts

  `derive_config`'s parts with no abort: `DeriveConfigT`'s, with `grow_one` through its no-abort contract and its heap
  use (`GrowB`), each part carrying `NEXT`'s bound past the entry's (`Nx`): `bL n` while both vectors have length `n`,
  `bA n` once `log_inv_rates` (length `n`) has room for its next element. `grow_one` is called only on a full vector,
  so its budget is `24 n + 79` at length `n`, below the bound's growth; at most six levels (`n ≤ 6`) keep the whole
  below `dcBudget`.

  ## Main definitions

  * `dcBudget`, `bL`, `bA`, `Nx`, `GrowB`, `LInvB`

  ## Main results

  * `fit_r`, `nx_r`, `fit_f`, `nx_f`, `head_okB`, `a_okB`, `b_okB`, `loopB`, `e2_okB`, `e3_okB`, `g0_okB`
-/

import Rv64mc.Proof.Whir.DeriveConfigT
import Rv64mc.Proof.Runtime.GrowOneB

namespace Rv64mc.Proof.Whir.DeriveConfigB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- `derive_config`'s heap: `bL 6`. -/
def dcBudget : Nat := 7230

/-- `NEXT`'s bound past the entry's while both vectors have length `n`. -/
def bL (n : Nat) : Nat := 30 + 200 * (n * n)

/-- `NEXT`'s bound past the entry's once `log_inv_rates`, of length `n`, has room for its next element. -/
def bA (n : Nat) : Nat := 30 + 100 * (n * n) + 100 * ((n + 1) * (n + 1))

/-- `NEXT` at most `b` past the entry's. -/
def Nx (env : Env) (m : MachineState) (b : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + b

/-- `RawVec<usize>::grow_one` with no abort, and its heap use. -/
def GrowB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env 8 8)
    (fun regs m r' m' => GrowOnePostB env 8 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + growOneBudget 8 regs m) GrowOut

private theorem cases5 {n : Nat} (hn : n ≤ 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega

/-- `grow_one` of `log_inv_rates` at length `n ≤ 5` fits. -/
theorem fit_r {N N0 H n : Nat} (hn : n ≤ 5) (hN : N ≤ N0 + bL n) (hf : N0 + dcBudget ≤ H) :
    N + ((3 * n + 9) * 8 + 7) ≤ H := by
  unfold bL at hN; unfold dcBudget at hf
  rcases cases5 hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- After `grow_one` of `log_inv_rates` at length `n`. -/
theorem nx_r {N N0 N' n : Nat} (hN : N ≤ N0 + bL n) (h' : N' ≤ N + ((3 * n + 9) * 8 + 7)) : N' ≤ N0 + bA n := by
  unfold bL at hN; unfold bA
  have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [e]; omega

/-- `grow_one` of `folds` at length `n ≤ 5` fits. -/
theorem fit_f {N N0 H n : Nat} (hn : n ≤ 5) (hN : N ≤ N0 + bA n) (hf : N0 + dcBudget ≤ H) :
    N + ((3 * n + 9) * 8 + 7) ≤ H := by
  unfold bA at hN; unfold dcBudget at hf
  rcases cases5 hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- After `grow_one` of `folds` at length `n`. -/
theorem nx_f {N N0 N' n : Nat} (hN : N ≤ N0 + bA n) (h' : N' ≤ N + ((3 * n + 9) * 8 + 7)) :
    N' ≤ N0 + bL (n + 1) := by
  unfold bA at hN; unfold bL
  have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [e] at hN ⊢; omega

theorem bL_le_bA (n : Nat) : bL n ≤ bA n := by
  unfold bL bA
  have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [e]; omega

theorem bA_le_bL (n : Nat) : bA n ≤ bL (n + 1) := by
  unfold bA bL
  have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [e]; omega

set_option rv_sym.heap true in
/-- The loop's head with no abort: the two last elements read, `log_inv_rates` grown if full. -/
theorem head_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat)
    {qp ql c : Word} (hc4 : c.toNat ≤ 4) {k : Nat} :
    ∀ R M, LInv env ret top regs m qp ql c k R M → Nx env m (bL (c.toNat - k + 1)) M →
      (∀ j R M, AInv env ret top regs m qp ql c j k R M → Nx env m (bA (j + 2)) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 188, ret, top⟩ :: rest, R, M⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hN hA
  obtain ⟨j, hcj, hinv⟩ := hinv
  replace hN : (env.next M).toNat ≤ (env.next m).toNat + bL (j + 2) := by
    unfold Nx at hN; rw [show c.toNat - k + 1 = j + 2 by omega] at hN; exact hN
  have hBM := hinv.2.2.2.2.1
  have hHf := hinv.2.2.2.2.2.1.1
  have hHr := hinv.2.2.2.2.2.1.2
  have hQ := hinv.2.2.2.2.2.2
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hpfl hprl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 8#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 * j + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  have hA2 : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 8#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 * j + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  rv_introT hinv
  clear hinv_28 hinv_33 hinv_38 hbf hbr
  rv_symT hp stop [188] with [hL, hlim] using [hgo]
  -- room: on to the next element
  · have hne : j + 2 ≠ (M.getMem (top + 18446744073709551448#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, h]; exact Nat.mod_eq_of_lt (M.getMem _).isLt))
    exact hA j _ _ ⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, hBM, ⟨hHf, hHr⟩,
      by omega, hQ⟩ (Nat.le_trans hN (Nat.add_le_add_left (bL_le_bA _) _))
  -- full: `grow_one`'s precondition
  all_goals
    have hcapv : (M.getMem (top + 18446744073709551448#64)).toNat = j + 2 := by
      rw [← hc, BitVec.toNat_ofNat]; omega
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, (hdr_r top).2]
      first
        | exact hcr
        | exact .inr ⟨hpr0, by unfold Env.Live; omega, hpra⟩
        | exact .inr (by unfold Env.Live; omega)
  · rw [(hdr_r top).1, hcapv]; omega
  · unfold Fits growOneBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, hcapv]
    exact fit_r (by omega) hN hfit
  -- grown
  · obtain ⟨hB1, hH1, hroom⟩ := grow_r hBM ⟨hHf, hHr⟩ hlim rfl hret1_14 hret1_25 hret1_15 hret1_16 hret1_17
      hret1_21 hret1_22
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, hcapv]
      at hret1_24
    exact hA j _ _ ⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, hB1, hH1, hroom, hQ⟩
      (nx_r hN hret1_24)

/-- A store into the heap keeps `NEXT`. -/
theorem next_heap {env : Env} {N : MachineState} {a v : Word} (ha : a.toNat < env.heapEnd.toNat) :
    env.next (N.setMem a v) = env.next N :=
  Tactic.next_setMem fun e => by have := env.layout; rw [e] at ha; omega

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- `log_inv_rates`' next element, its length, `folds` grown if full, with no abort. -/
theorem a_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat)
    {qp ql c : Word} (hc4 : c.toNat ≤ 4) {j k : Nat} :
    ∀ R M, AInv env ret top regs m qp ql c j k R M → Nx env m (bA (j + 2)) M →
      (∀ R M, BInv env ret top regs m qp ql c j k R M → Nx env m (bL (j + 3)) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 188, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hN hB
  unfold Nx at hN
  obtain ⟨hcj, -, -, -, hBM, ⟨hHf, hHr⟩, hroom, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  have hnM0 := hBM.1.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hpfl hprl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 * j + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  have hj3 : BitVec.ofNat 64 (j + 2) + 1#64 = BitVec.ofNat 64 (j + 3) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hinv
  clear hinv_28 hinv_33 hinv_39 hbf hbr
  have hhp : (env.next m).toNat ≤
      (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat ∧
      (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hha : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat <
      env.heapEnd.toNat := by omega
  have hB2 := (hBM.heap (v := R .x23 + R .x26 + 18446744073709551615#64) hlim hhp.1 hhp.2).stk
    (v := BitVec.ofNat 64 (j + 3)) (a := top + 18446744073709551464#64) hlim (by tn) (by tn)
  have hHf2 := (hHf.heap (v := R .x23 + R .x26 + 18446744073709551615#64) (by tn) (by tn) (by tn)
    hha).stk (a := top + 18446744073709551464#64) (v := BitVec.ofNat 64 (j + 3)) (ne_off (by decide))
    (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have hHr2 := (hHr.heap (v := R .x23 + R .x26 + 18446744073709551615#64) (by tn) (by tn) (by tn) hha).len
    (n' := j + 3) (ne_off (by decide)) (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551448#64) (by tn) hha)]
      omega)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551464#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64)
        (R .x23 + R .x26 + 18446744073709551615#64)).setMem (top + 18446744073709551464#64)
        (BitVec.ofNat 64 (j + 3))).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  have hn2 : env.next ((M.setMem (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64)
      (R .x23 + R .x26 + 18446744073709551615#64)).setMem (top + 18446744073709551464#64)
      (BitVec.ofNat 64 (j + 3))) = env.next M := by
    rw [Env.next_setMem_stack (by tn), next_heap hha]
  rv_symT hp stop [152] with [hL, hlim] using [hgo]
  all_goals simp only [hj3] at *
  -- room: on to `folds`' element
  · have hne : j + 2 ≠ (M.getMem (top + 18446744073709551424#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, h]; exact Nat.mod_eq_of_lt (M.getMem _).isLt))
    refine hB _ _ ⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, ?_, hB2, hHf2, ?_, hHr2,
      hQ⟩ ?_
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · rw [rd2 _ (by decide) (by tn)]; omega
    · unfold Nx; rw [hn2]; exact Nat.le_trans hN (Nat.add_le_add_left (bA_le_bL _) _)
  -- full: `grow_one`'s precondition
  all_goals
    have hcapv : (M.getMem (top + 18446744073709551424#64)).toNat = j + 2 := by
      rw [← hc, BitVec.toNat_ofNat]; omega
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1, (hdr_f top).2]
      first
        | exact hHf2.2.1
        | exact hHf2.1
        | exact hHf2.1.live
  · rw [(hdr_f top).1, rd2 _ (by decide) (by tn), hcapv]; omega
  · unfold Fits growOneBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1]
    rw [rd2 _ (by decide) (by tn), hcapv, hn2]
    exact fit_f (by omega) hN hfit
  -- grown
  · obtain ⟨hB1, hHf1, hroom, hHr1, hk19⟩ := grow_f hB2 hHf2 hHr2 hlim rfl hret1_14 hret1_25 hret1_15 hret1_16
      hret1_17 hret1_21 hret1_22
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1]
      at hret1_24
    refine hB _ _ ⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, ?_, hB1, hHf1, hroom,
      hHr1, hQ⟩ ?_
    · simp only [Tactic.rf]; rw [hk19, rd2 _ (by decide) (by tn)]
    · rw [rd2 18446744073709551424#64 (by decide) (by tn), hcapv] at hret1_24
      exact nx_f (n := j + 2) hN hret1_24

set_option rv_sym.heap true in
/-- `folds`' next element and length, then the exit test, with no abort: back to the head or on to the end. -/
theorem b_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql c : Word} {j k : Nat}
    (hX : ∀ R M, XInv env ret top regs m qp ql (j + 3) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩)
    (ih : ∀ k' R M, k' < k → LInv env ret top regs m qp ql c k' R M ∧ Nx env m (bL (c.toNat - k' + 1)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInv env ret top regs m qp ql c j k R M → Nx env m (bL (j + 3)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hN
  unfold Nx at hN
  obtain ⟨hcj, -, -, -, -, hBM, hHf, hroom, hHr, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  unfold Env.Live at hpfl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 * j + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  have hha : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat <
      env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤
      (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat ∧
      (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB3 := ((hBM.stk (v := BitVec.ofNat 64 (j + 3)) (a := top + 18446744073709551440#64) hlim (by tn) (by tn)).heap
    (v := 4#64) hlim hhp.1 (by rw [Env.next_setMem_stack (by tn)]; exact hhp.2))
  have hHf3 := (hHf.len (n' := j + 3) (ne_off (by decide)) (ne_off (by decide)) (by tn) (by omega)).heap
    (v := 4#64) (by tn) (by tn) (by tn) hha
  have hHr3 := (hHr.stk (a := top + 18446744073709551440#64) (v := BitVec.ofNat 64 (j + 3)) (ne_off (by decide))
    (ne_off (by decide)) (ne_off (by decide)) (by tn)).heap (v := 4#64) (by tn) (by tn) (by tn) hha
  have rd2 : ∀ c : Word, c ≠ 18446744073709551440#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (top + 18446744073709551440#64) (BitVec.ofNat 64 (j + 3))).setMem
        (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64) 4#64).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (heap_ne h2 hha), MachineState.getMem_setMem_ne (ne_off h1)]
  have hn3 : env.next ((M.setMem (top + 18446744073709551440#64) (BitVec.ofNat 64 (j + 3))).setMem
      (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64) 4#64) = env.next M := by
    rw [next_heap hha, Env.next_setMem_stack (by tn)]
  rv_introT hinv
  clear hinv_29 hinv_35 hinv_40 hbf
  rv_symT hp stop [168, 212] with [hlim]
  -- the ladder's end
  · exact hX _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, hB3,
      ⟨hHf3, hHr3⟩, hQ⟩
  -- back to the head
  · have hk := cnt_left hcj hc
    have h8 : BitVec.ofNat 64 (8 * j) + 8#64 = BitVec.ofNat 64 (8 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨j + 1, by omega,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, ?_, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, ?_, hB3, ⟨hHf3, hHr3⟩, hQ⟩, ?_⟩
    · simp only [Tactic.rf]; exact h8
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · unfold Nx; rw [hn3, show c.toNat - (k - 1) + 1 = j + 3 by omega]; exact hN

/-- The loop's invariant with no abort: `LInv`, `NEXT` at most `bL` of the vectors' length past the entry's. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql c : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m qp ql c k R M ∧ Nx env m (bL (c.toNat - k + 1)) M

/-- **The ladder's loop with no abort**, from its head. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat)
    {qp ql c : Word} (hc4 : c.toNat ≤ 4)
    (hX : ∀ n R M, XInv env ret top regs m qp ql n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvB env ret top regs m qp ql c k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (LInvB env ret top regs m qp ql c) fun _ R M hI ih =>
    head_okB env p i L hp hL hnG hgo hstk hal hW hfit hc4 R M hI.1 hI.2 fun _ R M hA hNA =>
      a_okB env p i L hp hL hnG hgo hstk hal hW hfit hc4 R M hA hNA
        (b_okB env p i L hp hstk (by omega) hal hW (hX _) ih)

set_option rv_sym.heap true in
/-- The first pass with no abort: `log_inv_rates`' second element and length, `folds` grown if full. -/
theorem e2_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat)
    {qp ql : Word}
    (hE : ∀ R M, E3Inv env ret top regs m qp ql R M → Nx env m (bL 2) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E2Inv env ret top regs m qp ql R M → Nx env m (bA 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hN
  unfold Nx at hN
  obtain ⟨-, -, -, -, hBM, ⟨hHf, hHr⟩, hroom, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hprl
  have hA1 : (M.getMem (top + 18446744073709551456#64) + 8#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 := toNat_add_ofNat (by omega)
  have hha : (M.getMem (top + 18446744073709551456#64) + 8#64).toNat < env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551456#64) + 8#64).toNat ∧
      (M.getMem (top + 18446744073709551456#64) + 8#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB2 := (hBM.heap (v := R .x22) hlim hhp.1 hhp.2).stk
    (v := 2#64) (a := top + 18446744073709551464#64) hlim (by tn) (by tn)
  have hHf2 := (hHf.heap (v := R .x22) (by tn) (by tn) (by tn) hha).stk (a := top + 18446744073709551464#64)
    (v := 2#64) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have hHr2 := (hHr.heap (v := R .x22) (by tn) (by tn) (by tn) hha).len (n' := 2) (ne_off (by decide))
    (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551448#64) (by tn) hha)]
      omega)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551464#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551456#64) + 8#64) (R .x22)).setMem (top + 18446744073709551464#64)
        2#64).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  have hn2 : env.next ((M.setMem (M.getMem (top + 18446744073709551456#64) + 8#64) (R .x22)).setMem
      (top + 18446744073709551464#64) 2#64) = env.next M := by
    rw [Env.next_setMem_stack (by tn), next_heap hha]
  have hnf := hHf.2.2.2.1
  rv_introT hinv
  clear hinv_24 hinv_29 hinv_35 hbr
  rv_symT hp stop [132] with [hL, hlim] using [hgo]
  -- room
  · have hne : 1 ≠ (M.getMem (top + 18446744073709551424#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h.symm)
    refine hE _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, by rv_closeT,
      by rv_closeT, hB2, hHf2, ?_, hHr2, hQ⟩ ?_
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · rw [rd2 _ (by decide) (by tn)]; omega
    · unfold Nx; rw [hn2]; exact Nat.le_trans hN (Nat.add_le_add_left (bA_le_bL _) _)
  -- full: `grow_one`'s precondition
  all_goals
    have hcapv : (M.getMem (top + 18446744073709551424#64)).toNat = 1 := by rw [hc]; rfl
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1, (hdr_f top).2]
      first
        | exact hHf2.2.1
        | exact hHf2.1
        | exact hHf2.1.live
  · rw [(hdr_f top).1, rd2 18446744073709551424#64 (by decide) (by tn), hcapv]; omega
  · unfold Fits growOneBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1]
    rw [rd2 18446744073709551424#64 (by decide) (by tn), hcapv, hn2]
    exact fit_f (n := 1) (by omega) hN hfit
  -- grown
  · obtain ⟨hB1, hHf1, hroom, hHr1, hk19⟩ := grow_f hB2 hHf2 hHr2 hlim rfl hret1_14 hret1_25 hret1_15 hret1_16
      hret1_17 hret1_21 hret1_22
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1]
      at hret1_24
    simp only [rd2 18446744073709551424#64 (by decide) (by tn), hcapv] at hret1_24
    refine hE _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, by rv_closeT,
      by rv_closeT, hB1, hHf1, hroom, hHr1, hQ⟩ (nx_f (n := 1) hN hret1_24)
    simp only [Tactic.rf]; rw [hk19, rd2 _ (by decide) (by tn)]

set_option rv_sym.heap true in
/-- The first pass with no abort: `folds`' second element and length, then the passes' count: none, or on to the
    loop's head. -/
theorem e3_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql : Word}
    (hX : ∀ R M, XInv env ret top regs m qp ql 2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩)
    (hLp : ∀ k R M, LInvB env ret top regs m qp ql ((regs .x11 + 18446744073709551604#64) >>> 2) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E3Inv env ret top regs m qp ql R M → Nx env m (bL 2) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hN
  obtain ⟨-, -, -, -, hBM, hHf, hroom, hHr, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  unfold Env.Live at hpfl
  have hA1 : (M.getMem (top + 18446744073709551432#64) + 8#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 := toNat_add_ofNat (by omega)
  have hha : (M.getMem (top + 18446744073709551432#64) + 8#64).toNat < env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551432#64) + 8#64).toNat ∧
      (M.getMem (top + 18446744073709551432#64) + 8#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB3 := (hBM.heap (v := 4#64) hlim hhp.1 hhp.2).stk (v := 2#64) (a := top + 18446744073709551440#64) hlim
    (by tn) (by tn)
  have hHf3 := (hHf.heap (v := 4#64) (by tn) (by tn) (by tn) hha).len (n' := 2) (ne_off (by decide))
    (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551424#64) (by tn) hha)]
      omega)
  have hHr3 := (hHr.heap (v := 4#64) (by tn) (by tn) (by tn) hha).stk (a := top + 18446744073709551440#64)
    (v := 2#64) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551440#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551432#64) + 8#64) 4#64).setMem (top + 18446744073709551440#64)
        2#64).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  have hn3 : env.next ((M.setMem (M.getMem (top + 18446744073709551432#64) + 8#64) 4#64).setMem
      (top + 18446744073709551440#64) 2#64) = env.next M := by
    rw [Env.next_setMem_stack (by tn), next_heap hha]
  rv_introT hinv
  clear hinv_24 hinv_30 hinv_35 hbf
  rv_symT hp stop [168, 212] with [hlim]
  -- no further pass
  · exact hX _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, hB3,
      ⟨hHf3, hHr3⟩, hQ⟩
  -- the loop
  · have hc0 : ((regs .x11 + 18446744073709551604#64) >>> 2).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hLp (((regs .x11 + 18446744073709551604#64) >>> 2).toNat - 1) _ _ ⟨⟨0, by omega,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, ?_, hB3, ⟨hHf3, hHr3⟩, hQ⟩,
      ?_⟩
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · unfold Nx at hN ⊢
      rw [hn3, show ((regs .x11 + 18446744073709551604#64) >>> 2).toNat -
        (((regs .x11 + 18446744073709551604#64) >>> 2).toNat - 1) + 1 = 2 by omega]
      exact hN

set_option rv_sym.heap true in
/-- The first pass with no abort: `log_inv_rates` (of capacity `1`) grown. -/
theorem g0_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hfit : (env.next m).toNat + dcBudget ≤ env.heapEnd.toNat)
    {qp ql : Word}
    (hE : ∀ R M, E2Inv env ret top regs m qp ql R M → Nx env m (bA 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G0Inv env L ret top regs m qp ql R M → M.getMem (top + 18446744073709551448#64) = 1#64 →
      Nx env m (bL 1) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hcap hN
  unfold Nx at hN
  obtain ⟨-, -, -, -, -, hBM, ⟨hHf, hHr⟩, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hprl
  have hcapv : (M.getMem (top + 18446744073709551448#64)).toNat = 1 := by rw [hcap]; rfl
  rv_introT hinv
  rv_symT hp stop [114] with [hL, hlim] using [hgo]
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, (hdr_r top).2]
      first
        | exact hcr
        | exact .inr ⟨hpr0, by unfold Env.Live; omega, hpra⟩
        | exact .inr (by unfold Env.Live; omega)
  · rw [(hdr_r top).1, hcapv]; omega
  · unfold Fits growOneBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, hcapv]
    exact fit_r (n := 1) (by omega) hN hfit
  · obtain ⟨hB1, hH1, hroom⟩ := grow_r hBM ⟨hHf, hHr⟩ hlim rfl hret1_14 hret1_25 hret1_15 hret1_16 hret1_17
      hret1_21 hret1_22
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, hcapv]
      at hret1_24
    exact hE _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT,
      by rv_closeT, by rv_closeT, hB1, hH1, hroom, hQ⟩ (nx_r (n := 1) hN hret1_24)

end Rv64mc.Proof.Whir.DeriveConfigB
