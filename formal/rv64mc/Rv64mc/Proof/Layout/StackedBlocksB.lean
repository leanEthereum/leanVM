/-
  Rv64mc.Proof.Layout.StackedBlocksB

  `stacked_blocks` (186) never aborts where the heap at entry holds its budget (`SpecB`): the first block (`4` words
  and `alloc`'s rounding, `39` bytes) and, for each of at most `n` pushes, one `reserve(1)` of a full vector of at
  most `n` words (`reserve`'s charge `24 n + 79`): `39 + n (24 n + 79)` for `n` columns. `alloc` and `reserve` are
  called under their second contracts (`AllocB`, `ReserveB`), so `handle_error` is reached on no path. The push loop
  carries `HB`: the blocks' length at most the column reached, and `NEXT` within the charge of the pushes done. The
  proof is `StackedBlocksT.total`'s, its parts restated (`store1B`, `pushB`, `firstB`).

  ## Main definitions

  * `sbCost`, `sbBudget`, `PreB`, `SpecB`, `HB`, `PInvB`, `FInvB`

  ## Main results

  * `push_next`, `store1B`, `pushB`, `firstB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.StackedBlocksT
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Layout.StackedBlocksB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Layout.ColumnKappasT (PostT)
open Rv64mc.Proof.Layout.StackedBlocksT
open Rv64mc.Gen.Verifier.Layout.StackedBlocks (Link tmpl)

/-- One push's charge on the heap for `n` columns: `reserve(1)` of a full vector of at most `n` words. -/
def sbCost (n : Nat) : Nat := 24 * n + 79

/-- `stacked_blocks`' budget for `n` columns: the first block, and a charge per push. -/
def sbBudget (regs : Reg → Word) (_m : MachineState) : Nat := 39 + (regs .x11).toNat * sbCost (regs .x11).toNat

/-- The precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env sbBudget regs m

/-- **`stacked_blocks` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

/-- The push loop's heap: the blocks' length at most the column `c` reached, `NEXT` within the first block and a
    charge per block. -/
def HB (env : Env) (m : MachineState) (top : Word) (n c : Nat) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551544#64)).toNat ≤ c ∧
    (env.next M).toNat ≤ (env.next m).toNat + 39 + (M.getMem (top + 18446744073709551544#64)).toNat * sbCost n

/-- The push loop's head: `PInv` and `HB` at the column in `x19`. -/
def PInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInv env m top ret regs k R M ∧ HB env m top (regs .x11).toNat (R .x19).toNat M

/-- **The push's two stores keep `NEXT`.** -/
theorem push_next {env : Env} {m M : MachineState} {top ret v : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hM : MemOk env m top ret regs M) (hV : RV env m top M)
    (hroom : (M.getMem (top + 18446744073709551544#64)).toNat + 1 ≤ (M.getMem (top + 18446744073709551528#64)).toNat)
    (eA : (M.getMem (top + 18446744073709551536#64) + M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551544#64)).toNat) :
    env.next ((M.setMem (M.getMem (top + 18446744073709551536#64) +
        M.getMem (top + 18446744073709551544#64) <<< 3) v).setMem (top + 18446744073709551544#64)
        (M.getMem (top + 18446744073709551544#64) + 1#64)) = env.next M := by
  have hlay := env.layout
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have e72 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  obtain ⟨a1, n1, -⟩ := heap_store (v := v) hlim hM (by rw [eA]; omega) (by rw [eA]; omega)
  obtain ⟨-, n2, -⟩ := frame_store (a := top + 18446744073709551544#64)
    (v := M.getMem (top + 18446744073709551544#64) + 1#64) hlim a1 (by omega) (by omega)
  rw [n2, n1]

/-- `reserve`'s charge for one more element of a vector at `a` (`regs .x10 = a`, `regs .x11 = 1`). -/
theorem rb_eq {regs : Reg → Word} {m : MachineState} {a : Word} (h10 : regs .x10 = a) (h11 : regs .x11 = 1#64) :
    reserveBudget 8 regs m = (2 * (vecCap m a).toNat + (vecLen m a).toNat + 1 + 8) * 8 + 7 := by
  unfold reserveBudget; rw [h10, h11]; rfl

/-- **`reserve(1)` of a full vector of `L < n` words fits** the budget's charge for it. -/
theorem fit_step {N L n E a c : Nat} (hL : L + 1 ≤ n) (ha : a ≤ N + 39 + L * sbCost n) (hc : L = c)
    (hf : N + (39 + n * sbCost n) ≤ E) : a + ((2 * c + L + 1 + 8) * 8 + 7) ≤ E := by
  have h1 : (L + 1) * sbCost n ≤ n * sbCost n := Nat.mul_le_mul_right _ hL
  have h2 : (L + 1) * sbCost n = L * sbCost n + sbCost n := Nat.succ_mul _ _
  have h3 : 24 * L + 79 ≤ sbCost n := by unfold sbCost; omega
  subst hc
  omega

/-- **After `reserve(1)` of a full vector of `L < n` words**, `NEXT` within the charge of `L + 1` pushes. -/
theorem fit_next {N L n a b c : Nat} (hL : L + 1 ≤ n) (ha : a ≤ N + 39 + L * sbCost n) (hc : L = c)
    (hb : b ≤ a + ((2 * c + L + 1 + 8) * 8 + 7)) : b ≤ N + 39 + (L + 1) * sbCost n := by
  have h2 : (L + 1) * sbCost n = L * sbCost n + sbCost n := Nat.succ_mul _ _
  have h3 : 24 * L + 79 ≤ sbCost n := by unfold sbCost; omega
  subst hc
  omega

/-- **The first block's stores keep `NEXT`.** -/
theorem init_next {env : Env} {m M : MachineState} {top ret P v : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hM : MemOk env m top ret regs M)
    (hP1 : (env.next m).toNat ≤ P.toNat) (hP2 : P.toNat + 32 = (env.next M).toNat) :
    env.next ((((M.setMem P v).setMem (top + 18446744073709551528#64) 4#64).setMem
      (top + 18446744073709551536#64) P).setMem (top + 18446744073709551544#64) 1#64) = env.next M := by
  have hlay := env.layout
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e88 := es 18446744073709551528#64 88 rfl (by omega)
  have e80 := es 18446744073709551536#64 80 rfl (by omega)
  have e72 := es 18446744073709551544#64 72 rfl (by omega)
  obtain ⟨a1, n1, -⟩ := heap_store (v := v) hlim hM hP1 (by omega)
  obtain ⟨a2, n2, -⟩ := frame_store (a := top + 18446744073709551528#64) (v := 4#64) hlim a1 (by omega) (by omega)
  obtain ⟨a3, n3, -⟩ := frame_store (a := top + 18446744073709551536#64) (v := P) hlim a2 (by omega) (by omega)
  obtain ⟨-, n4, -⟩ := frame_store (a := top + 18446744073709551544#64) (v := 1#64) hlim a3 (by omega) (by omega)
  rw [n4, n3, n2, n1]

set_option rv_sym.heap true in
/-- **The push itself** (`store1` carrying `HB`), from instruction 118 (room for one more): the column stored, the
    length counted, then the next column (78) or the return. -/
theorem store1B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {c : Nat}
    (h78 : ∀ R M, PBase env m top ret regs R M → (R .x20).toNat = c + 1 → c + 1 < (regs .x11).toNat →
      HB env m top (regs .x11).toNat (c + 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PBase env m top ret regs R M → (R .x20).toNat = c + 1 →
      (M.getMem (top + 18446744073709551544#64)).toNat + 1 ≤ (M.getMem (top + 18446744073709551528#64)).toNat →
      (M.getMem (top + 18446744073709551544#64)).toNat ≤ c →
      (env.next M).toNat ≤ (env.next m).toNat + 39 +
        ((M.getMem (top + 18446744073709551544#64)).toNat + 1) * sbCost (regs .x11).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB h20 hroom hlc hnb
  have hlay := env.layout
  have hex := exit hp hL hk hA
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  obtain ⟨hS, -, -, hM, hV, h22, h18⟩ := id hB
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := id hV
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hs : (M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551544#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eA : (M.getMem (top + 18446744073709551536#64) + M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551544#64)).toNat := by
    rw [BitVec.toNat_add, hs]; omega
  have wA := Multilinear.StackOffsetsT.elem_ok (j := (M.getMem (top + 18446744073709551544#64)).toNat)
    (c := (M.getMem (top + 18446744073709551528#64)).toNat) v3 v5 v6 hnM hW1 eA (by omega)
  obtain ⟨a2, b2, c2⟩ := push_mem (v := R .x19) hstk hM hV hroom eA
  have n2 := push_next (v := R .x19) hstk hM hV hroom eA
  have hHB : ∀ v, HB env m top (regs .x11).toNat (c + 1) ((M.setMem (M.getMem (top + 18446744073709551536#64) +
      M.getMem (top + 18446744073709551544#64) <<< 3) v).setMem (top + 18446744073709551544#64)
      (M.getMem (top + 18446744073709551544#64) + 1#64)) := fun v => by
    have n2' := push_next (v := v) hstk hM hV hroom eA
    unfold HB
    rw [MachineState.getMem_setMem_eq, toNat_add_ofNat (by omega), n2']
    exact ⟨by omega, hnb⟩
  rv_introT hB
  rv_symT hp stop [78, 130] with [hL]
  · exact h78 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, a2, b2,
      by simp only [Tactic.rf, MachineState.getMem_setMem_eq],
      c2.symm⟩ h20 (by have := BitVec.lt_def.1 hc; omega) (hHB _)
  · exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a2 b2

set_option rv_sym.heap true in
/-- **The push loop** with no abort, from its head to the return. -/
theorem pushB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needQ needO needR : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnR : 96 + needR ≤ need)
    (hq : HoldsT env p L.qkeccakSlot.idx needQ (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.QkeccakSlot.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (ho : HoldsT env p L.isOutputLane.idx needO (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.IsOutputLane.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hfit : Fits env sbBudget regs m)
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) :
    ∀ k R M, PInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PInvB env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hex := exit hp hL hk hA
  obtain ⟨⟨hB, c, hck, hx19⟩, hHB⟩ := hI
  rw [hx19] at hHB
  have h78 : ∀ R' M', PBase env m top ret regs R' M' → (R' .x20).toNat = c + 1 → c + 1 < (regs .x11).toNat →
      HB env m top (regs .x11).toNat (c + 1) M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' h20 hlt hH
    obtain ⟨-, -, -, hM', hV', -, -⟩ := id hB'
    rv_introT hB'
    rv_symT hp stop [86] with [hL]
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', hV', rfl, rfl⟩, c + 1,
      by omega, h20⟩, by simp only [Tactic.rf]; rw [h20]; exact hH⟩
  have h82 : ∀ R' M', PBase env m top ret regs R' M' → (R' .x20).toNat = c + 1 →
      HB env m top (regs .x11).toNat (c + 1) M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' h20 hH
    obtain ⟨-, -, -, hM', hV', -, -⟩ := id hB'
    rv_introT hB'
    rv_symT hp stop [86, 130] with [hL]
    · exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM' hV'
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h20]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', hV', rfl, rfl⟩, c + 1,
        by omega, h20⟩, by simp only [Tactic.rf]; rw [h20]; exact hH⟩
  have h118 := store1B hp hL hk hA (c := c) h78
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  obtain ⟨hS, -, -, hM, hV, h22, h18⟩ := id hB
  have e20 : (R .x19 + 1#64).toNat = c + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  rv_introT hB
  rv_symT hp stop [82, 118] with [hL] using [hq, ho, hres]
  all_goals
    obtain ⟨hM1, hk1, hn1⟩ := keep_none hstk hM hret1_14 hret1_15 hret1_18 keep1_1
    have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e88 := es 18446744073709551528#64 88 rfl (by omega)
    have e80 := es 18446744073709551536#64 80 rfl (by omega)
    have e72 := es 18446744073709551544#64 72 rfl (by omega)
    have q1 := hk1 (top + 18446744073709551528#64) (by omega)
    have q2 := hk1 (top + 18446744073709551536#64) (by omega)
    have q3 := hk1 (top + 18446744073709551544#64) (by omega)
    have hV1 := rv_keep hV q1 q2 q3 hn1
    have hH1 : HB env m top (regs .x11).toNat (c + 1) m1 := by
      obtain ⟨h1, h2⟩ := hHB
      unfold HB; rw [q3]; exact ⟨by omega, by omega⟩
  · exact h82 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM1, hV1, q3.symm, q2.symm⟩ e20 hH1
  all_goals
    obtain ⟨hM2, hk2, hn2⟩ := keep_none hstk hM1 hret2_14 hret2_15 hret2_18 keep2_1
    have q1' := (hk2 (top + 18446744073709551528#64) (by omega)).trans q1
    have q2' := (hk2 (top + 18446744073709551536#64) (by omega)).trans q2
    have q3' := (hk2 (top + 18446744073709551544#64) (by omega)).trans q3
    have hV2 := rv_keep hV q1' q2' q3' (by omega)
    have hH2 : HB env m top (regs .x11).toNat c m2 := by
      obtain ⟨h1, h2⟩ := hHB
      unfold HB; rw [q3']; exact ⟨by omega, by omega⟩
  · exact h82 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM2, hV2, q3'.symm, q2'.symm⟩ e20
      ⟨by have := hH2.1; omega, hH2.2⟩
  · -- room left: no `reserve`
    obtain ⟨v1, -, -, -, -, -⟩ := hV
    have hne : (M.getMem (top + 18446744073709551544#64)).toNat ≠ (M.getMem (top + 18446744073709551528#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    exact h118 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM2, hV2, q3'.symm, q2'.symm⟩ e20
      (by rw [q3', q1']; omega) hH2.1 (hH2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  all_goals
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hV2
  · rw [cap_at, ptr_at]; exact .inr (by unfold Env.Live; omega)
  · rw [cap_at]; exact w2
  · rw [cap_at, ptr_at]; exact .inr ⟨w3, by unfold Env.Live; omega, w6⟩
  · rw [cap_at]; exact w2
  all_goals
    have hfull : (m2.getMem (top + 18446744073709551544#64)).toNat =
        (m2.getMem (top + 18446744073709551528#64)).toNat := by
      rw [q3', q1']; exact congrArg BitVec.toNat hc
    have hlc : (m2.getMem (top + 18446744073709551544#64)).toNat + 1 ≤ (regs .x11).toNat := by
      have := hH2.1; omega
  -- `reserve(1)`'s `Fits`: one charge
  · rw [rb_eq (a := top + 18446744073709551528#64) (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq,
      ↓reduceIte]) (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]),
      Runtime.VecHdrT.vecCap_eq, len_at]
    unfold Fits sbBudget at hfit
    exact fit_step hlc hH2.2 hfull hfit
  · -- full: `reserve(1)`, then the pointer reloaded
    obtain ⟨hM3, hV3, l3, hr3⟩ := after_resv1 hstk hM2 ⟨w1, w2, w3, w4, w5, w6⟩ hret3_14 (fun b hb => hb) hret3_15
      hret3_27 keep3_1 hret3_16 hret3_17 hret3_18 hret3_22 hret3_23 hret3_24
    rw [rb_eq (a := top + 18446744073709551528#64) (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq,
      ↓reduceIte]) (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]),
      Runtime.VecHdrT.vecCap_eq, len_at] at hret3_26
    have l3' : (m3.getMem (top + 18446744073709551544#64)).toNat = (m2.getMem (top + 18446744073709551544#64)).toNat :=
      by rw [l3, q3']
    exact h118 _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM3, hV3, by simp only [Tactic.rf]; rw [l3, q3'], rfl⟩
      e20 hr3 (by rw [l3']; exact hH2.1) (by rw [l3']; exact fit_next hlc hH2.2 hfull hret3_26)

/-- The first loop's head (instruction 34) with `k + 1` columns left from `c` (`x19`), no block found yet, `NEXT`
    kept since the entry. -/
def FInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Saved top regs R ∧ R .x9 = regs .x11 ∧ R .x18 = 1#64 ∧ MemOk env m top ret regs M ∧
    (∃ c, c + k + 1 = (regs .x11).toNat ∧ (R .x19).toNat = c) ∧ (env.next M).toNat ≤ (env.next m).toNat

set_option rv_sym.heap true in
/-- **The first loop** with no abort, to the first column with a block of its own (then the push loop) or the empty
    result. -/
theorem firstB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needQ needO needA needR needH : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need) (hnH : 96 + needH ≤ need)
    (hq : HoldsT env p L.qkeccakSlot.idx needQ (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.QkeccakSlot.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (ho : HoldsT env p L.isOutputLane.idx needO (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.IsOutputLane.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hfit : Fits env sbBudget regs m)
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) :
    ∀ k R M, FInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvB env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hex := exit hp hL hk hA
  have hem := empty hp hL hk hA
  have hpush := pushB hp hL hnQ hnO hnR hq ho hres hfit hk hneed hA
  obtain ⟨hS, -, -, hM, ⟨c, hck, hx19⟩, hN⟩ := id hI
  have h30 : ∀ R' M', (Saved top regs R' ∧ R' .x9 = regs .x11 ∧ R' .x18 = 1#64) → MemOk env m top ret regs M' →
      (R' .x20).toNat = c + 1 → (env.next M').toNat ≤ (env.next m).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' hM' h20 hN'
    rv_introT hB'
    rv_symT hp stop [34, 144] with [hL]
    · exact hem _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM'
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h20]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', ⟨c + 1, by omega, h20⟩, hN'⟩
  obtain ⟨hstk, hW, h16, hown, hwin, hal8⟩ := id hA
  have e20 : (R .x19 + 1#64).toNat = c + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  rv_introT hI
  rv_symT hp stop [30, 130, 86] with [hL] using [hq, ho, hal, hhe]
  all_goals
    obtain ⟨hM1, -, -⟩ := keep_none hstk hM hret1_14 hret1_15 hret1_18 keep1_1
  · exact h30 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hM1 e20 (by have := hret1_17; omega)
  all_goals
    obtain ⟨hM2, -, -⟩ := keep_none hstk hM1 hret2_14 hret2_15 hret2_18 keep2_1
  · exact h30 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hM2 e20
      (by have := hret1_17; have := hret2_17; omega)
  -- `alloc`'s `Fits`: the first block
  · show (env.next m2).toNat + ((32#64 : Word).toNat + 7) ≤ env.heapEnd.toNat
    have := hret1_17
    have := hret2_17
    unfold Fits sbBudget at hfit
    simp only [show (32#64 : Word).toNat = 32 from rfl]
    omega
  -- `alloc`'s block is not null: `handle_error` is not reached
  · intro _ _ _ _ _ _
    exfalso
    have := hW.next_ge
    have := hM.2.1.1
    have := hret1_14.1
    have := hret2_14.1
    rw [hc] at hret3_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret3_16
    omega
  all_goals
    obtain ⟨hM3, -, hn3⟩ := keep_none hstk hM2 hret3_14 hret3_15 hret3_20 keep3_1
    have hge := hW.next_ge
    have hnm := hM.2.1.1
    have hn1 := hret1_14.1
    have hn2 := hret2_14.1
    obtain ⟨a4, b4, r72, r80⟩ := init1 (v := R .x19) hstk hM3 hge (by omega)
      (by have := hret3_18; simp only [BitVec.toNat_ofNat] at this; omega) hret3_17
  · exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a4 b4
  · have n4 := init_next (P := r3 .x10) (v := R .x19) hstk hM3 (by omega)
      (by have := hret3_18; simp only [BitVec.toNat_ofNat] at this; omega)
    have h19 : (env.next m3).toNat ≤ (env.next m2).toNat + ((32#64 : Word).toNat + 7) := hret3_19
    simp only [show (32#64 : Word).toNat = 32 from rfl] at h19
    have hH : HB env m top (regs .x11).toNat (c + 1) ((((m3.setMem (r3 .x10) (R .x19)).setMem
        (top + 18446744073709551528#64) 4#64).setMem (top + 18446744073709551536#64) (r3 .x10)).setMem
        (top + 18446744073709551544#64) 1#64) := by
      unfold HB
      rw [r72, n4]
      have := hret1_17
      have := hret2_17
      simp only [BitVec.toNat_ofNat]
      omega
    rv_symT hp stop [86] with [hL]
    exact hpush (k - 1) _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, a4, b4, r72.symm, r80.symm⟩, c + 1,
      by have := BitVec.lt_def.1 hc; omega, e20⟩, by simp only [Tactic.rf]; rw [e20]; exact hH⟩

set_option rv_sym.heap true in
/-- **`stacked_blocks` with no abort**, with 96 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needO needA needR needH : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need) (hnH : 96 + needH ≤ need)
    (hq : HoldsT env p L.qkeccakSlot.idx needQ (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.QkeccakSlot.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (ho : HoldsT env p L.isOutputLane.idx needO (fun _ _ => True)
      (fun r m r' m' => Spec.Layout.IsOutputLane.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    SpecB env p i need := by
  rv_autoT hp stop [34, 144] with [hL]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hA : Args env m top regs := ⟨hlim, hpre_12, hpre_11, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9⟩
  · exact empty hp hL hk hA _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM0
  · have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    refine firstB hp hL hnQ hnO hnA hnR hnH hq ho hal hres hhe hpre_10 hk hpre_3 hA ((regs .x11).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM0, ⟨0, by omega, rfl⟩, Nat.le_of_eq ?_⟩
    rw [Env.next_setMem_stack (by rw [es _ 64 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 56 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 48 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 40 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 32 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 24 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 16 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [es _ 8 rfl (by omega)]; omega)]

/-- `PreB` at the heap end `hE = NEXT + sbBudget`: the result's slot `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + sbBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨ho, Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hge, ha⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`stacked_blocks`' heap use**: `NEXT` at most `sbBudget` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + sbBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.StackedBlocksB

/-- info: 'Rv64mc.Proof.Layout.StackedBlocksB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StackedBlocksB.total
