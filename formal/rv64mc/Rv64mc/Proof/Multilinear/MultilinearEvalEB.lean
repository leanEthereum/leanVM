/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEB

  `multilinear_eval::<E>` (90) never aborts on a heap holding its budget (`specB`): `MultilinearEvalET`'s total
  contract with no stopping set, under `PreB`, `MultilinearEvalET.PreT` and `Fits env mleBudget`,
  `mleBudget = 64 N + 160 + k scaledBudget` for a table of `N` and a point of `k` elements: the copy's buffer and
  `Vec::reserve`'s budget (as `SelectorPointB.spBudget`), and one `Scaled` table per coordinate (`Scaler::new`).
  Where the sizes check passes, `N = 2^k`, so each coordinate halves a power of two: the point loop's length is
  `2^(k - j)` after `j` coordinates (`BInvB`, `IInvB`, `OInvB`), and the final read finds one value (`FInvB`), so its
  bounds check passes; `alloc` never returns null (no `handle_error`), and `reserve`, `Scaler::new` and `Scaler::mul`
  are taken with their second contracts. The heap through the loops: `NEXT + j scaledBudget` at most the heap's end
  with `j` coordinates left, carried across a part's stepping by a transport (`hT`).

  ## Main definitions

  * `mleBudget`, `PreB`, `specB`, `FInvB`, `IInvB`, `BInvB`, `OInvB`, `AInvB`, `CInvB`

  ## Main results

  * `fin_ok`, `inner_ok`, `body_ok`, `outer_ok`, `after_ok`, `copy_ok`, `pow_of_sizes`, `entry_ok`, `total`,
    `preB_lower`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalKB

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE PreT Mem slots Buf FInv Pt Fr OInv IInv BInv AInv CInv
  call_back store2 shr1 cnt n_ne shl4 hdr3 grow_out err_ok)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget)
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

/-- The copy's buffer of `N` elements, `reserve`'s budget for them, and one `Scaled` table per coordinate. -/
def mleBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * (regs .x12).toNat + 160 + scaledBudget * (regs .x14).toNat

/-- The precondition with no abort: `MultilinearEvalET.PreT` and `Fits` of `mleBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env mleBudget regs m

/-- `PreB` and the table and the point, unless empty, allocated before the entry or on the stack (`Placed`, for
    `HoldsT.within`). -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ ((regs .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (regs .x11) (16 * (regs .x12).toNat)) ∧
    ((regs .x14).toNat = 0 ∨ Runtime.WinB.Placed env m (regs .x13) (16 * (regs .x14).toNat))

/-- **`multilinear_eval::<E>` with no abort**: it returns, writing at most the slot. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) (SretOut 24)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The final read with one value left. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m q N R M ∧ (R .x19).toNat = 1

set_option rv_sym.heap true in
/-- **The final read**: `cur[0]` (one value left, so the bounds check passes) into the slot as `Ok`, the epilogue,
    the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ R M, FInvB env ret top regs m q N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  obtain ⟨⟨-, h19, hq, hs, hM⟩, h1⟩ := id hinv
  rv_introT hinv
  rv_symT hp with [hL, hlim] using [hpanic]
  have hl := hwS.lt
  have o : ∀ k : Nat, k < 24 → SretOut 24 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  rw [hs]
  exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM.1 (o 8 (by omega))
    (hwS.ne_next_add (o := 8) (by omega))) (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega)))
    (by simpa using o 0 (by omega)) (hwS.ne_next (Nat.le_refl _) (by omega))

/-- The point loop's head with `k` coordinates left from the current one: `OInv`, the new length `2^(k - 1)`, and
    room for a table per coordinate left after the current one. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m q N k R M ∧ (R .x19).toNat = 2 ^ (k - 1) ∧
    (env.next M).toNat + scaledBudget * (k - 1) ≤ env.heapEnd.toNat

/-- The inner loop's head: `IInv` and the room `OInvB` asks. -/
def IInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k h t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m q N k h t R M ∧ (env.next M).toNat + scaledBudget * (k - 1) ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: `cur[2 i]` and `cur[2 i + 1]` read, `Scaler::mul` of their sum, `cur[i]`
    stored, then back to the head (one pair fewer) or to the point loop's head. -/
theorem inner_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k h : Nat} (hB : Buf env m q N) (hh : h = 2 ^ (k - 1))
    (hnext : ∀ R M, OInvB env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, IInvB env ret top regs m q N k h t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvB env ret top regs m q N k h) fun t R M hIB ih => ?_
  obtain ⟨hI, hX⟩ := hIB
  have hT : ∀ M' : MachineState, (env.next M').toNat ≤ (env.next M).toNat →
      (env.next M').toNat + scaledBudget * (k - 1) ≤ env.heapEnd.toNat := fun M' h => by omega
  clear hX
  have hlay := env.layout
  obtain ⟨-, h19, h2h, hPt, h24, hFr, hM, hnx, h25, ht1, hth, h27, h23, hS⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (IInv env ret top regs m q N k h t R M) := ⟨hI⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  clear hI hPt hFr hM
  rv_introT hR
  rv_symT hp stop [168, 124] with [hL, hlim, hS] using [hmul, hpanic]
  -- the scaler, at `Scaler::mul`'s call
  · have e : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
    rcases hS with h | ⟨hv, hl⟩
    · exact .inl h
    · exact .inr ⟨hv, by rw [Runtime.VecHdrT.vecLen_eq, e] at hl; exact hl⟩
  all_goals
    obtain ⟨-, -, -, hPt, -, hFr, hM, -⟩ := hpack.down
    have hw := hB.2.1.lt
    obtain ⟨hM1, hk1⟩ := call_back hret2_14 keep2_1 (by assumption) hret2_15 hlim hM
    have hnx1 : q.toNat + 16 * N ≤ (env.next m2).toNat := by have := hret2_14.1; omega
    have hn2M : (env.next m2).toNat ≤ (env.next M).toNat :=
      (by assumption : (env.next m2).toNat ≤ (env.next M).toNat + 0)
    have hb8 : q.toNat + 8 ≤ (R .x23).toNat := by omega
    have hb : (R .x23).toNat + 8 ≤ q.toNat + 16 * N := by omega
    obtain ⟨hM2, hn2, hk2⟩ := store2 (v := r2 .x10 ^^^ MachineState.getMem M (R .x27 + 18446744073709551600#64))
      (w := r2 .x11 ^^^ MachineState.getMem M (R .x27 + 18446744073709551608#64)) hM1 hlim hB hnx1 hb8 hb
    have hFr2 : Fr top regs q ((m2.setMem (R .x23 + 18446744073709551608#64)
        (r2 .x10 ^^^ MachineState.getMem M (R .x27 + 18446744073709551600#64))).setMem (R .x23)
        (r2 .x11 ^^^ MachineState.getMem M (R .x27 + 18446744073709551608#64))) := by
      obtain ⟨f1, f2, f3⟩ := hFr
      exact ⟨(hk2 _ (by tn)).trans ((hk1 _ (by tn)).trans f1), (hk2 _ (by tn)).trans ((hk1 _ (by tn)).trans f2),
        (hk2 _ (by tn)).trans ((hk1 _ (by tn)).trans f3)⟩
    have hS2 : ScalerMulSafeT.ScalerOk env ((m2.setMem (R .x23 + 18446744073709551608#64)
        (r2 .x10 ^^^ MachineState.getMem M (R .x27 + 18446744073709551600#64))).setMem (R .x23)
        (r2 .x11 ^^^ MachineState.getMem M (R .x27 + 18446744073709551608#64))) (top + 18446744073709551488#64) :=
      hS.keep (by tn) (by rw [hn2]; exact hret2_14.1) fun b h1 h2 => by
        have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
        rw [hk2 _ (by omega), hk1 _ (by omega)]
  -- back to the head, one pair fewer
  · have hx25 : (R .x25 + 18446744073709551615#64).toNat = (R .x25).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ht2 : t ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [hx25]; omega))
    refine ih (t - 1) _ _ (by omega) ⟨⟨rfl, h19, h2h, hPt, rfl, hFr2, hM2, by rw [hn2]; exact hnx1, ?_, by omega,
      by omega, ?_, ?_, hS2⟩, hT _ (by rw [hn2]; exact hn2M)⟩
    all_goals simp only [Tactic.rf]
    · omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the last pair: the point loop's head
  · exact hnext _ _ ⟨⟨rfl, by simp only [Tactic.rf]; omega, hPt, rfl, hFr2, hM2, by rw [hn2]; exact hnx1⟩,
      by simp only [Tactic.rf]; omega, hT _ (by rw [hn2]; exact hn2M)⟩

/-- The point loop's body with `k` coordinates left: `BInv`, the current length `2^k`, room for `k` tables. -/
def BInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env ret top regs m q N k R M ∧ (R .x18).toNat = 2 ^ k ∧
    (env.next M).toNat + scaledBudget * k ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **The point loop's body**: the coordinate read, `Scaler::new` into the frame, then the point loop's head (no pair)
    or the inner loop from its first pair. -/
theorem body_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k : Nat} (hB : Buf env m q N)
    (hnext : ∀ R M, OInvB env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvB env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIB
  obtain ⟨hI, hpow, hX⟩ := hIB
  have hk1' : 1 ≤ k := hI.2.2.1.2.1
  -- the room for this coordinate's table, and for the rest after it
  have hFit : (env.next M).toNat + scaledBudget ≤ env.heapEnd.toNat := by
    have : scaledBudget ≤ scaledBudget * k := Nat.le_mul_of_pos_right _ hk1'
    omega
  have hT : ∀ M' : MachineState, (env.next M').toNat ≤ (env.next M).toNat + scaledBudget →
      (env.next M').toNat + scaledBudget * (k - 1) ≤ env.heapEnd.toNat := fun M' h => by
    have : scaledBudget * (k - 1) + scaledBudget = scaledBudget * k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1']
    omega
  clear hX
  have hlay := env.layout
  obtain ⟨-, h18, hPt, h24, hFr, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (BInv env ret top regs m q N k R M) := ⟨hI⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  obtain ⟨-, hk1, hwx, hax⟩ := hPt
  clear hI hFr hM
  rv_introT hR
  rv_symT hp stop [168, 124] with [hL, hlim] using [hnew]
  all_goals
    obtain ⟨-, -, hPt, -, hFr, hM, -⟩ := hpack.down
    have hS : ScalerMulSafeT.ScalerOk env m1 (top + 18446744073709551488#64) := by
      by_cases hu : (R .x18 >>> 1).toNat ≤ 255
      · exact .inl (hret1_16 hu).1
      · exact .inr ⟨(hret1_17 (by omega)).1, (hret1_17 (by omega)).2.1⟩
    have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    obtain ⟨hM1, hk1⟩ := hM.call_at (K := 104) (F := 160) slots (by omega) hlim (by tn) hret1_14
      (fun a ha => by
        simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
          ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at ha
        omega)
      keep1_1 hret1_19 hret1_15
    simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at hk1
    have hFr1 : Fr top regs q m1 := by
      obtain ⟨f1, f2, f3⟩ := hFr
      exact ⟨(hk1 _ (by tn) (by tn)).trans f1, (hk1 _ (by tn) (by tn)).trans f2,
        (hk1 _ (by tn) (by tn)).trans f3⟩
    have hnx1 : q.toNat + 16 * N ≤ (env.next m1).toNat := by have := hret1_14.1; omega
    have hn2 := shr1 (R .x18)
    have hX1 := hT m1 hret1_18
    have hp2 : 2 ^ k / 2 = 2 ^ (k - 1) := by
      rw [show k = k - 1 + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel]
    have hp1 := Nat.one_le_two_pow (n := k - 1)
  -- no pair: refuted, the length `2^k` has a pair
  · exact absurd (congrArg BitVec.toNat hc) (by rw [hn2, hpow, hp2]; simp)
  -- the inner loop: `x10 = min((n + 1) / 2, n / 2 - 1)` is `n / 2 - 1`
  all_goals
    have hB' := hB
    obtain ⟨-, hwq, -⟩ := hB'
    have := hwq.lt
    have hh1 : 1 ≤ (R .x18).toNat / 2 := by
      have : (R .x18 >>> 1).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
      omega
    have hc1 : ((R .x18 + 1#64) >>> 1).toNat = ((R .x18).toNat + 1) / 2 := by
      rw [shr1, toNat_add_ofNat (by omega)]
    have hm1 : (R .x18 >>> 1 + 18446744073709551615#64).toNat = (R .x18).toNat / 2 - 1 := by
      rw [BitVec.toNat_add, hn2, BitVec.toNat_ofNat]; omega
  · rw [BitVec.lt_def, hc1, hm1] at hc; omega
  · refine inner_ok env p i L hp hL hnM hnP hmul hpanic hstop hstk hal hW hB (by rw [hpow, hp2]) hnext
      ((R .x18).toNat / 2) _ _
      ⟨⟨rfl, hn2, by omega, hPt, rfl, hFr1, hM1, hnx1, ?_, hh1, le_rfl, ?_, ?_, hS⟩, hX1⟩
    all_goals simp only [Tactic.rf]
    · rw [cnt _ _ (by rw [hm1, hc1]; omega) (by rw [hm1]; omega), hc1, hm1]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hFr.2.2, toNat_add_ofNat (by omega)]; omega


set_option rv_sym.heap true in
/-- **The point loop**, from its head: the next coordinate, then the final read (none left) or the body, whose inner
    loop comes back to the head with one coordinate fewer. -/
theorem outer_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ k R M, OInvB env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env ret top regs m q N) fun k R M hIB ih => ?_
  obtain ⟨hI, h19p, hX⟩ := hIB
  have hpX : PLift ((env.next M).toNat + scaledBudget * (k - 1) ≤ env.heapEnd.toNat) := ⟨hX⟩
  clear hX
  have hlay := env.layout
  obtain ⟨-, h19, ⟨h21, hk1, hwx, hax⟩, h24, hFr, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Fr top regs q M ∧ Mem env ret top regs m M) := ⟨hFr, hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hwl := hwx.lt
  clear hI hFr hM
  rv_introT hR
  rv_symT hp stop [130, 216] with [hL, hlim]
  all_goals
    obtain ⟨hFr, hM⟩ := hpack.down
    have h9 : (R .x9 + 16#64).toNat = (R .x9).toNat + 16 := toNat_add_ofNat (by omega)
  -- none left: the final read
  · have hk1' : k = 1 := by have := congrArg BitVec.toNat hc; omega
    exact fin_ok env p i L hp hL hnP hpanic hk hstop hstk hal hW hwS haS hoS hB _ _
      ⟨⟨rfl, h19, hFr.1, hFr.2.1, hM⟩, by simp only [Tactic.rf]; rw [h19p, hk1']; rfl⟩
  -- the point loop's body, one coordinate fewer
  · have hk2 : k ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    refine body_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨rfl, h19, ⟨?_, by omega, ?_, ?_⟩, rfl, hFr, hM, hnx⟩, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · omega
    · exact hwx.sub (by omega) (by omega)
    · omega
    · exact h19p
    · exact hpX.down

/-- After the copy: `AInv` and room for a table per coordinate. -/
def AInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m q N R M ∧ (env.next M).toNat + scaledBudget * (regs .x14).toNat ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **After the copy**: the buffer and the slot's address saved in the frame, then the final read (no point) or the
    point loop's body from the first coordinate. -/
theorem after_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hpt : SliceE env (regs .x13) (regs .x14)) {q : Word} {N : Nat} (hB : Buf env m q N)
    (hN2 : N = 2 ^ (regs .x14).toNat) :
    ∀ R M, AInvB env ret top regs m q N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIB
  obtain ⟨hI, hX⟩ := hIB
  have hpX : PLift ((env.next M).toNat + scaledBudget * (regs .x14).toNat ≤ env.heapEnd.toNat) := ⟨hX⟩
  clear hX
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h18, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧
    R .x13 = q := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1⟩
  have hcode := hM.2.1
  clear hI hM
  rv_introT hR
  rv_symT hp stop [130, 216] with [hL, hlim]
  all_goals
    have hM := hpack.down
    have e72 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
    have e64 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    have e80 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
    have hM1 := (hM.slot (F := 160) (a := top + 18446744073709551472#64) (v := regs .x10) slots hlim (by omega)
      (by omega)).1
    have hM2 := (hM1.slot (F := 160) (a := top + 18446744073709551464#64) (v := q) slots hlim (by omega)
      (by omega)).1
    have r72 : ((M.setMem (top + 18446744073709551472#64) (regs .x10)).setMem (top + 18446744073709551464#64)
        q).getMem (top + 18446744073709551472#64) = regs .x10 := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  -- no point: the final read
  · have hk0 : (regs .x14).toNat = 0 := by have := congrArg BitVec.toNat hc; simpa using this
    exact fin_ok env p i L hp hL hnP hpanic hk hstop hstk hal hW hwS haS hoS hB _ _
      ⟨⟨rfl, by simp only [Tactic.rf]; omega, MachineState.getMem_setMem_eq, r72, hM2⟩,
        by simp only [Tactic.rf]; rw [h18, hN2, hk0]; rfl⟩
  -- the point loop's body from the first coordinate
  · obtain ⟨hwp, hap⟩ := hpt.resolve_left fun h => hc (BitVec.eq_of_toNat_eq h)
    have := hwp.lt
    have hM3 := (hM2.slot (F := 160) (a := top + 18446744073709551480#64) (v := q + 8#64) slots hlim (by omega)
      (by omega))
    refine body_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB
      (outer_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hk hstop hstk hal hW hwS haS hoS hB _) _ _
      ⟨⟨rfl, by simp only [Tactic.rf]; omega, ⟨?_, ?_, hwp, hap⟩, rfl,
        ⟨?_, ?_, MachineState.getMem_setMem_eq⟩, hM3.1, ?_⟩, by simp only [Tactic.rf]; rw [h18, hN2], ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    · have : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), r72]
    · rw [hM3.2, (hM1.slot (F := 160) (a := top + 18446744073709551464#64) (v := q) slots hlim (by omega)
        (by omega)).2, (hM.slot (F := 160) (a := top + 18446744073709551472#64) (v := regs .x10) slots hlim
        (by omega) (by omega)).2]
      exact hnx
    · rw [hM3.2, (hM1.slot (F := 160) (a := top + 18446744073709551464#64) (v := q) slots hlim (by omega)
        (by omega)).2, (hM.slot (F := 160) (a := top + 18446744073709551472#64) (v := regs .x10) slots hlim
        (by omega) (by omega)).2]
      exact hpX.down

/-- The copy loop's head: `CInv` and room for a table per coordinate. -/
def CInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  CInv env ret top regs m q N t R M ∧ (env.next M).toNat + scaledBudget * (regs .x14).toNat ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **The copy loop**, from its head: an element read and stored in the buffer, then back to the head (one fewer)
    or past the loop. -/
theorem copy_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word} {N : Nat} (hB : Buf env m q N)
    (hwa : InWin env (regs .x11) (16 * N)) (haa : (regs .x11).toNat % 8 = 0)
    (hafter : ∀ R M, AInvB env ret top regs m q N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, CInvB env ret top regs m q N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CInvB env ret top regs m q N) fun t R M hIB ih => ?_
  obtain ⟨hI, hX⟩ := hIB
  have hpX : PLift ((env.next M).toNat + scaledBudget * (regs .x14).toNat ≤ env.heapEnd.toNat) := ⟨hX⟩
  clear hX
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h18, h20, h21, h10, ht1, htN, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧
    R .x13 = q := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1⟩
  have hcode := hM.2.1
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hwl := hwa.lt
  have hwq := hB.2.1.lt
  have hfq := hB.1
  clear hI hM
  rv_introT hR
  rv_symT hp stop [92, 106] with [hlim]
  all_goals
    have hM := hpack.down
    obtain ⟨hM2, hn2, -⟩ := store2 (b := R .x10) (v := MachineState.getMem M (R .x20 + 18446744073709551608#64))
      (w := MachineState.getMem M (R .x20)) hM hlim hB hnx (by omega) (by omega)
    have e20 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
    have e10 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  -- back to the head, one element fewer
  · have ht2 : t ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    exact ih (t - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, h18, by simp only [Tactic.rf]; omega, h21,
      by simp only [Tactic.rf]; omega, by omega, by omega, hM2, by rw [hn2]; exact hnx⟩,
      by rw [hn2]; exact hpX.down⟩
  -- the last element: past the loop
  · exact hafter _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, h18, hM2, by rw [hn2]; exact hnx⟩, by rw [hn2]; exact hpX.down⟩

/-- The sizes check passed (`point.len() < 64` and `mle.len() == 1 << point.len()`): the table has `2^k` elements. -/
theorem pow_of_sizes {a b : Word}
    (h : ¬ (BinOp.ult.eval b 64#64 &&& BinOp.ult.eval (a ^^^ 1#64 <<< (b &&& 63#64).toNat) 1#64 = 0#64)) :
    a.toNat = 2 ^ b.toNat := by
  simp only [BinOp.eval] at h
  by_cases h1 : b.ult 64#64 = true
  · by_cases h2 : (a ^^^ 1#64 <<< (b &&& 63#64).toNat).ult 1#64 = true
    · have hx : a ^^^ 1#64 <<< (b &&& 63#64).toNat = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.ult, decide_eq_true_eq] at h2; simp at h2 ⊢; omega
      have ha : a = 1#64 <<< (b &&& 63#64).toNat := by
        have := congrArg (· ^^^ 1#64 <<< (b &&& 63#64).toNat) hx
        simpa [BitVec.xor_assoc] using this
      have hb : b.toNat < 64 := by simpa [BitVec.ult] using h1
      have hk : (b &&& 63#64).toNat = b.toNat := by
        rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hp : 2 ^ b.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
      rw [ha, BitVec.toNat_shiftLeft, hk]
      simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hp]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      exact (h (by simp)).elim
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    exact (h (by simp)).elim

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 28): the sizes checked (else `Err` into the slot and the return), the buffer
    allocated (`handle_error` on none), the header built, up to `reserve`'s call. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 160 + needA ≤ need) (hnH : 160 + needH ≤ need)
    {needR : Nat} (hnR : 160 + needR ≤ need) (hres : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) {needN needM needP : Nat} (hnN : 160 + needN ≤ need)
    (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hmle : SliceE env (regs .x11) (regs .x12)) (hpt : SliceE env (regs .x13) (regs .x14)) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 → R .x10 = regs .x10 → R .x11 = regs .x11 →
      R .x12 = regs .x12 →
      R .x13 = regs .x13 → R .x14 = regs .x14 → Mem env ret top regs m M →
      (env.next M).toNat + mleBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 h12 h13 h14 hM hfit
  have hpF : PLift ((env.next M).toNat + mleBudget regs m ≤ env.heapEnd.toNat) := ⟨hfit⟩
  clear hfit
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 := ⟨h2, h10, h11, h12, h13, h14⟩
  have hpack : PLift (Mem env ret top regs m M ∧ SliceE env (regs .x11) (regs .x12) ∧
    env.Owned m top (regs .x10) 24 ∧
    InWin env (regs .x10) 24) := ⟨⟨hM, hmle, hoS, hwS⟩⟩
  have hcode := hM.2.1
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  clear hM hmle hoS hwS
  rv_introT hR
  rv_symT hp stop [92, 232] with [hL, hlim] using [hac, hhe, hres]
  all_goals obtain ⟨hM, hmle, hoS, hwS⟩ := hpack.down
  -- the sizes refused
  · exact err_ok env p i L hp hk hstk (by omega) hal hW hwS haS hoS _ _ rfl rfl rfl hM
  all_goals
    have hN : (regs .x12).toNat ≠ 0 := by first | exact n_ne hc | exact n_ne hc_1
    have hN2 : (regs .x12).toNat = 2 ^ (regs .x14).toNat := by
      first | exact pow_of_sizes hc | exact pow_of_sizes hc_1
    have hfit := hpF.down
    unfold mleBudget at hfit
    obtain ⟨hwa, haa⟩ := hmle.resolve_left hN
    have hwl := hwa.lt
    have hwa' := hwa
    unfold InWin at hwa'
    have := hW.heapEnd_le
    have h16 := shl4 (x := regs .x12) (by omega)
  -- `alloc`'s size and `Fits`
  · rw [h16]; omega
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [h16]; omega
  all_goals
    have hge := hW.next_ge
    obtain ⟨hcap, hptr, hnx3⟩ := hdr3 (X := m1) (a := regs .x12) (b := r1 .x10) (c := 0#64) hlim
  -- the header a vector's, for `reserve`, and `reserve`'s `Fits`
  · rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; omega
  · rw [hcap]; omega
  · rw [hcap, hptr]; right
    refine ⟨by omega, ?_, hret1_17⟩
    unfold Env.Live; rw [hnx3]; omega
  · rw [hcap]; omega
  · have : (0#64 : Word).toNat = 0 := rfl
    omega
  · have hA : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
    simp only [reserveBudget, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, hA, MachineState.getMem_setMem_eq]
    rw [← Runtime.VecHdrT.vecCap_eq, show vecCap _ _ = _ from hcap]
    have h19 := hret1_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h19
    rw [h16] at h19
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  -- `reserve` found the room: the copy loop from the first element
  · have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
    have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have hM1 := (call_back hret1_14 keep1_1 hret1_20 hret1_15 hlim hM).1
    have hM2 := ((hM1.slot (F := 160) (a := top + 18446744073709551488#64) (v := regs .x12) slots hlim (by omega)
      (by omega)).1.slot (F := 160) (a := top + 18446744073709551496#64) (v := r1 .x10) slots hlim (by omega)
      (by omega)).1.slot (F := 160) (a := top + 18446744073709551504#64) (v := 0#64) slots hlim (by omega)
      (by omega)
    have hA : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
    have hB8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
    have r0 : (((m1.setMem (top + 18446744073709551488#64) (regs .x12)).setMem (top + 18446744073709551496#64)
        (r1 .x10)).setMem (top + 18446744073709551504#64) 0#64).getMem (top + 18446744073709551504#64) = 0#64 :=
      MachineState.getMem_setMem_eq
    have hlen3 : m3.getMem (top + 18446744073709551504#64) = 0#64 := by
      have h := hret3_16
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, hA, r0] at h
      exact h
    have hroom := hret3_17 (by
      rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hA, r0, MachineState.getMem_setMem_ne
        (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_eq]
      simp)
    have hptr3 : m3.getMem (top + 18446744073709551496#64) = r1 .x10 := by
      have h := hroom.2
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, hB8, MachineState.getMem_setMem_ne
        (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq] at h
      exact h
    obtain ⟨hM3, -⟩ := hM2.1.call_at (K := 104) (F := 160) slots (by omega) hlim (by tn) hret3_14
      (fun a ha => grow_out (by omega) (by
        simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha))
      keep3_1 hret3_27 hret3_15
    have hnm3 := hret3_14.1
    rw [hnx3] at hnm3
    have hBuf : Buf env m (r1 .x10) (regs .x12).toNat :=
      ⟨by omega, .inl ⟨by omega, by have := hret1_14.2.1; omega⟩, hret1_17⟩
    have hwq := hBuf.2.1.lt
    refine copy_ok env p i L hp hstk (by omega) hal hW hBuf hwa haa
      (after_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hk hstop hstk hal hW hwS haS hoS hpt hBuf hN2)
      (regs .x12).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by omega, le_rfl, hM3, by omega⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact hptr3
    · rw [hlen3, BitVec.zero_add]
    · rw [toNat_add_ofNat (by omega)]
    · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), h16]; omega
    · rw [hlen3, hptr3, BitVec.zero_shiftLeft, BitVec.zero_add, toNat_add_ofNat (by omega)]
    -- the room left for the tables after the buffer and `reserve`
    · have h26 := hret3_26
      simp only [reserveBudget, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, Lprog.updReg_apply,
        Tactic.rf, reduceCtorEq, ↓reduceIte, hA, r0] at h26
      rw [← Runtime.VecHdrT.vecCap_eq, show vecCap _ _ = _ from hcap] at h26
      have h19 := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h19
      rw [h16] at h19
      have : (0#64 : Word).toNat = 0 := rfl
      omega

set_option rv_sym.heap true in
/-- **`multilinear_eval::<E>` never aborts under `Fits` of `mleBudget`**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needN needM needP needH : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnH : 160 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    specB env p i need := by
  rv_autoT hp stop [28] with [hL]
  rw [hpre_2] at hpre_8
  refine entry_ok env p i L hp hL hnA hnH hnR hres hac hhe hnN hnM hnP hnew hmul hpanic hk hstop hpre_3 hpre_13
    hpre_14 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 _ _ rfl rfl rfl rfl rfl rfl ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · -- the prologue's stores are on the stack: `NEXT` kept
    repeat rw [Tactic.next_setMem (Tactic.next_ne_of_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hpre_12

/-- `PreB` at the heap end `NEXT + mleBudget`: the slot is the caller's; the table and the point, unless empty,
    `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m)
    (hE' : (env.next m).toNat + mleBudget regs m = hE.toNat) : PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hw, ha, ho, ht1, ht2⟩, hf⟩, p1, p2⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hl : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨⟨OwnSliceB.inWin_lower hw ho hlim hn hl, ha, ho, ?_, ?_⟩, ?_⟩, p1, p2⟩
  · rcases ht1 with h0 | ⟨hw1, ha1⟩
    · exact .inl h0
    rcases p1 with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw1 hp hn hl, ha1⟩
  · rcases ht2 with h0 | ⟨hw2, ha2⟩
    · exact .inl h0
    rcases p2 with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw2 hp hn hl, ha2⟩
  · show (env.next m).toNat + mleBudget regs m ≤ _
    rw [Env.lowerHeap_heapEnd (by omega)]
    omega

/-- `specB` under `PreBP`, which adds what `HoldsT.within` asks. -/
theorem totalP {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (PreBP env) (fun _ _ _ _ => True) (SretOut 24) :=
  Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, _, _⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Multilinear.MultilinearEvalEB

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalEB.total' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalEB.total
