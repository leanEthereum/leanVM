/-
  Rv64mc.Proof.Multilinear.EqKernelB

  `eq_kernel` never aborts on a heap holding its budget (`specB`): `EqKernelT`'s total contract with no stopping set,
  under `PreB`, `EqKernelT.PreT` and `Fits env eqBudget`, `eqBudget = 64 2^len + 160 + len scaledBudget`: the
  vector of `2^len` elements (`from_elem`, `FromElemStatedB.fromElemBudget`), and one `Scaled` table per coordinate
  (`Scaler::new`, `ScaledNewB.scaledBudget`). `Fits` bounds `64 2^len` below the heap's end, so `len < 26`: the vector
  has `2^len` elements, every coordinate `i < len` passes the check `2 << i ≤ N`, and `i ≠ 63`, so neither
  `slice_index_fail` nor `panic_fmt` is reached; `from_elem`, `Scaler::new` and `Scaler::mul` are taken with their
  second contracts and heap use (`FromElemSpecBW`, `ScalerNewB.safeB`, `ScalerMulB.safeB`, `HoldsT.within`'s
  postconditions).

  The proof is `EqKernelT`'s, its loops' invariants extended (`Ext`): `N = 2^len`, `len < 26`, and `NEXT` at most
  `NEXT + 64 N + 160 + i scaledBudget` at coordinate `i` (after `Scaler::new`, `i + 1`), the bound the next
  `Scaler::new`'s `Fits` reads.

  ## Main definitions

  * `eqBudget`, `PreB`, `specB`, `Ext`

  ## Main results

  * `inner`, `outer`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Proof.Multilinear.ScalerNewB
import Rv64mc.Proof.Multilinear.ScalerMulB

namespace Rv64mc.Proof.Multilinear.EqKernelB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk)
open Rv64mc.Proof.Multilinear.EqKernelT (PreT PostT Frm OInv IInv FInv shl_toNat half_bytes pass_mem fin_ok
  mem_call buf_of)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)
open Rv64mc.Proof.Runtime.FromElemStatedB (fromElemBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

/-- The vector of `2^len` elements and one `Scaled` table per coordinate. -/
def eqBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * 2 ^ (regs .x12).toNat + 160 + scaledBudget * (regs .x12).toNat

/-- The precondition with no abort: `EqKernelT.PreT`, `Fits` of `eqBudget`, and the point, unless empty, allocated
    before the entry or on the stack (`Placed`, for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env eqBudget regs m ∧
    ((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (16 * (regs .x12).toNat))

/-- **`eq_kernel` with no abort**: `EqKernelT.PostT`, writing at most the result's header. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- What the loops add: the vector's length `2^len`, `len < 26`, and `NEXT` at most `c` tables past the vector's
    budget. -/
def Ext (env : Env) (regs : Reg → Word) (m : MachineState) (N : Word) (c : Nat) (M : MachineState) : Prop :=
  N.toNat = 2 ^ (regs .x12).toNat ∧ (regs .x12).toNat < 26 ∧
    (env.next M).toNat ≤ (env.next m).toNat + 64 * N.toNat + 160 + scaledBudget * c

/-- The inner loop's head: `IInv` and `Ext` with `c` tables. -/
def IInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (k c j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m N q k j R M ∧ Ext env regs m N c M

/-- A store below the heap's end keeps `NEXT`. -/
theorem next_heap {env : Env} {M : MachineState} {a v : Word} (ha : a.toNat < env.heapEnd.toNat) :
    env.next (M.setMem a v) = env.next M :=
  Tactic.next_setMem (Tactic.ne_of_toNat (by have := env.layout; omega))

/-- **One pass of the inner loop keeps `NEXT`**: `Scaler::mul` (`m1`) keeps it, and the four stores into the
    buffer lie below the heap's end. -/
theorem pass_next {env : Env} {M m1 : MachineState} {N q x18 x26 : Word} {h j : Nat}
    (hn1 : (env.next m1).toNat ≤ (env.next M).toNat) (hq3 : q.toNat + 16 * N.toNat ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (h18 : x18.toNat + 16 * j = q.toNat + 8 + 16 * h) (h26 : x26.toNat + 16 * j = q.toNat + 8 + 32 * h)
    (hj1 : 1 ≤ j) (hjh : j ≤ h) (h2h : 2 * h ≤ N.toNat) (v1 v2 v3 v4 : Word) :
    (env.next ((((m1.setMem (x26 + 18446744073709551608#64) v1).setMem x26 v2).setMem
      (x18 + 18446744073709551608#64) v3).setMem x18 v4)).toNat ≤ (env.next M).toNat := by
  have e26 : (x26 + 18446744073709551608#64).toNat = x26.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e18 : (x18 + 18446744073709551608#64).toNat = x18.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [next_heap (by omega), next_heap (by rw [e18]; omega), next_heap (by omega), next_heap (by rw [e26]; omega)]
  exact hn1

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: one pair; back to the head, or on to the next coordinate or the exit; `NEXT`
    kept (`Ext` carried across the pass by `pass_next`, stated before the stepping as `hT` so that the stepping
    does not carry it). -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 128 + needM ≤ need)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat) {N q : Word} {k c : Nat}
    (hout : ∀ R M, 2 ≤ k → OInv env ret top regs m N q (k - 1) R M → Ext env regs m N c M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FInv env ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInvB env ret top regs m N q k c j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvB env ret top regs m N q k c) fun j R M hIB ih => ?_
  obtain ⟨hI, hX⟩ := hIB
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, h18, h26, h27, hj1, hjh, h2h, hS, hF⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  have hT : ∀ M' : MachineState, (env.next M').toNat ≤ (env.next M).toNat → Ext env regs m N c M' :=
    fun M' h => ⟨hX.1, hX.2.1, by have := hX.2.2; omega⟩
  clear hX
  rv_introT hI
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hmul]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hS
  all_goals
    have hn1 : (env.next m1).toNat ≤ (env.next M).toNat + 0 := by assumption
    obtain ⟨hF2, hS2⟩ := pass_mem hlim ho hF hS hret1_14 keep1_1 keep1_2 (by assumption) (by assumption) h18 h26 hj1
      hjh h2h
      (r1 .x10) (r1 .x11) (M.getMem (R .x18 + 18446744073709551608#64) ^^^ r1 .x10) (M.getMem (R .x18) ^^^ r1 .x11)
    have hX2 := hT _ (pass_next (by omega) hq3 hnx h18 h26 hj1 hjh h2h
      (r1 .x10) (r1 .x11) (M.getMem (R .x18 + 18446744073709551608#64) ^^^ r1 .x10) (M.getMem (R .x18) ^^^ r1 .x11))
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, h19l, h8, h20, hk1, ?_, ?_, h27,
      ?_, ?_, h2h, hS2, hF2⟩, hX2⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega
  -- the exit
  · exact hfin _ _ ⟨rfl, hF2⟩
  -- the next coordinate
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine hout _ _ hk2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, h20, by omega, hF2⟩ hX2
    all_goals simp only [Tactic.rf]
    all_goals rw [toNat_add_ofNat (by omega)]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega

/-- The outer loop's head: `OInv` and `Ext` with the tables of the coordinates done. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m N q k R M ∧ Ext env regs m N (R .x19).toNat M

set_option rv_sym.heap true in
/-- **The outer loop**, from its head: the checks (which pass: `2^(i + 1) ≤ 2^len = N`, `i < 26`), `Scaler::new`
    under `Fits` (from `Ext` and the entry's `Fits`), then the inner loop; one coordinate fewer left after each. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needM needS needP : Nat} (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need)
    (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hpt : InWin env (regs .x11) (16 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0) {N q : Word}
    (hfit : (env.next m).toNat + eqBudget regs m ≤ env.heapEnd.toNat)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hfin : ∀ R M, FInv env ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvB env ret top regs m N q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env ret top regs m N q) fun k R M hIB ih => ?_
  obtain ⟨hI, hX⟩ := hIB
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, hF⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  obtain ⟨hpw, hpa⟩ := hpt
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  obtain ⟨hXN, hX26, hXn⟩ := hX
  have hpos : 1 ≤ 2 ^ (R .x19).toNat := Nat.one_le_two_pow
  have hp59 : 2 ^ (R .x19).toNat < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) h19l
  have hs1 : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs2 : (2#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs16 : (16#64 <<< (R .x19 &&& 63#64).toNat).toNat = 16 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  -- this coordinate's check passes: `2^(i + 1) ≤ 2^len = N`
  have h2N : 2 * 2 ^ (R .x19).toNat ≤ N.toNat := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show (R .x19).toNat + 1 ≤ (regs .x12).toNat by omega)
    rw [Nat.pow_succ] at this; omega
  have hi26 : (R .x19).toNat < 26 := by omega
  -- the next table fits
  have hFit : (env.next M).toNat + scaledBudget ≤ env.heapEnd.toNat := by
    unfold eqBudget at hfit
    have : scaledBudget * (R .x19).toNat + scaledBudget ≤ scaledBudget * (regs .x12).toNat := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hT : ∀ M' : MachineState, (env.next M').toNat ≤ (env.next M).toNat + scaledBudget →
      Ext env regs m N ((R .x19).toNat + 1) M' :=
    fun M' h => ⟨hXN, hX26, by rw [Nat.mul_succ]; omega⟩
  clear hXn
  rv_introT hI
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hnew, hsif, hpf]
  -- `i > 59`: refuted
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  -- the inner loop's head
  have hi1 : (R .x19).toNat + 1 < 59 := by omega
  have hF3 := EqKernelT.Frm.new hlim ho hF hret3_14 (fun a ha => by
    simpa only [Spec.Multilinear.Scaler.NewOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
    keep3_1 keep3_2 (by assumption) (by assumption)
  have hS3 : ScalerOk env m3 (top + 18446744073709551488#64) := by
    by_cases hu : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat ≤ 255
    · exact .inl (hret3_16 hu).1
    · have h17 := hret3_17 (by omega)
      simp only [Field.ScaledNewT.PostT, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h17
      exact .inr ⟨h17.1, h17.2.1⟩
  have hX3 := hT m3 (by assumption)
  have hx11 := half_bytes hs16 hpos (by omega)
  refine inner env p i L hp hL hnM hmul hstk hal hW ho (k := k) (c := (R .x19).toNat + 1)
    (fun R' M' hk2 h hx => ih (k - 1) R' M' (by omega) ⟨h, by
      rwa [show (R' .x19).toNat = (R .x19).toNat + 1 by have := h.2.2.2.2.2.2.2.1; omega]⟩) hfin
    (2 ^ (R .x19).toNat) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, hi1, h8, h20, hk1, ?_, ?_, ?_,
      hpos, Nat.le_refl _, h2N, hS3, hF3⟩, hX3⟩
  all_goals simp only [Tactic.rf]
  · rw [toNat_add_ofNat (by omega)]
  · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs16]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, toNat_add_ofNat (by omega), hs16, hx11]; omega

/-- `Fits` of `eqBudget` bounds `len` below `26` (the heap ends at most at `HEAP_END`), so `1 << (len & 63)` is
    `2^len`. -/
theorem len_small {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hW : Windows env top m)
    (hfit : (env.next m).toNat + eqBudget regs m ≤ env.heapEnd.toNat) :
    (regs .x12).toNat < 26 ∧ (1#64 <<< (regs .x12 &&& 63#64).toNat).toNat = 2 ^ (regs .x12).toNat := by
  have hhe := hW.heapEnd_le
  unfold eqBudget at hfit
  have h26 : (regs .x12).toNat < 26 := by
    by_contra h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
    have : (2 : Nat) ^ 26 = 67108864 := by decide
    omega
  refine ⟨h26, ?_⟩
  have := Nat.pow_lt_pow_right (a := 2) (by decide) h26
  rw [shl_toNat (by omega) (by simp; omega)]; simp

set_option rv_sym.heap true in
/-- **`eq_kernel` never aborts under `Fits` of `eqBudget`**: `from_elem` into `sret` (its `Fits` from the entry's),
    the first element stored, then the outer loop or, for an empty point, the exit. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needN needM needS needP needB : Nat} (hnF : 128 + needF ≤ need) (hnN : 128 + needN ≤ need)
    (hnM : 128 + needM ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need) (hnB : 128 + needB ≤ need)
    (hfe : Runtime.FromElemStatedB.FromElemSpecBW env p L.fromElemGlobal.idx needF)
    (hnew : HoldsT env p L.new.idx needN (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut)
    (hmul : HoldsT env p L.mul.idx needM (ScalerMulB.SafePreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_8
  obtain ⟨h26, hN⟩ := len_small hpre_14 hpre_11
  have hfin := fun N q hN =>
    fin_ok env p i L hp (by omega : 128 ≤ need) hk hpre_3 hpre_13 hpre_14 (N := N) (q := q) hN
  rv_symT hp stop [80, 154] with [hL, hlim] using [hfe, hpbc]
  -- `from_elem`'s `Fits`: the vector's `2^len` elements
  on_goal 1 =>
    simp only [fromElemBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    unfold eqBudget at hpre_11
    rw [hN]; omega
  -- `vec[0]`'s bounds check: the vector has `2^len ≥ 1` elements
  on_goal 1 =>
    have h22 := congrArg BitVec.toNat hret1_22
    rw [hN, Runtime.VecHdrT.vecLen_eq, hc] at h22
    have := Nat.one_le_two_pow (n := (regs .x12).toNat)
    simp at h22; omega
  all_goals
    have hlay := env.layout
    have hhe := hpre_14.heapEnd_le
    have hn1 := hret1_14.2.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := buf_of hret1_19 hret1_20 hret1_21 (by assumption)
    rw [Runtime.VecHdrT.vecPtr_eq] at b3 b4 b5
  · rw [inWindow_iff]; omega
  · exact b4
  · rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  all_goals
    obtain ⟨hM1, hn0⟩ := mem_call (m := m) (regs := regs) (ret := ret) hlim ho
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      hret1_14 (fun a ha => by
        simpa only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 hret1_25 hret1_15
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by rw [← hret1_22]; omega)
    rw [Runtime.VecHdrT.vecPtr_eq] at hf1
    have hF1 : Frm env ret top regs m (vecLen m1 (regs .x10)) (m1.getMem (regs .x10 + 8#64)) m1 :=
      ⟨hM1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, rfl, rfl, b1, b2, b3, b4, b5,
        by omega⟩
    obtain ⟨hF2, -⟩ := EqKernelT.Frm.store hlim ho hF1 (a := m1.getMem (regs .x10 + 8#64)) (by omega) (by omega)
      1#64
    obtain ⟨hF3, -⟩ := EqKernelT.Frm.store hlim ho hF2 (a := m1.getMem (regs .x10 + 8#64) + 8#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega) 0#64
  -- no coordinate: the exit
  · exact hfin _ _ hret1_22 _ _ ⟨rfl, hF3⟩
  -- the outer loop
  · have hlen : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    have hpt := hpre_10.resolve_left hlen
    have hpw := hpt.1
    unfold InWin at hpw
    refine outer env p i L hp hL hnN hnM hnS hnP hnew hmul hsif hpf hpre_3 hpre_13 hpre_14 ho hpt hpre_11
      hstop (hfin _ _ hret1_22) (regs .x12).toNat _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hF3⟩, ?_, h26, ?_⟩
    all_goals try simp only [Tactic.rf]
    · simp
    · simp
    · simp
    · simp; rw [Nat.shiftLeft_eq]; omega
    · rw [hret1_22, hN]
    · rw [next_heap (by rw [toNat_add_ofNat (by omega)]; omega), next_heap (by omega)]
      have h24 := hret1_24
      simp only [fromElemBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h24
      rw [hret1_22]
      simp only [BitVec.toNat_ofNat]
      omega

/-- `PreB` at the heap end `NEXT + eqBudget`: the slot is the caller's, the point `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + eqBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho, hpt⟩, hf, hpl⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨⟨OwnSliceB.inWin_lower hw ho hlim hn (by omega), ha, ho, ?_⟩, ?_, hpl⟩
  · rcases hpt with h0 | ⟨hpw, hpa⟩
    · exact .inl h0
    rcases hpl with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hpw hp hn (by omega), hpa⟩
  · show (env.next m).toNat + eqBudget regs m ≤ _
    rw [Env.lowerHeap_heapEnd (by omega)]
    omega

end Rv64mc.Proof.Multilinear.EqKernelB

/-- info: 'Rv64mc.Proof.Multilinear.EqKernelB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqKernelB.total
