/-
  Rv64mc.Proof.Multilinear.MultilinearEvalKW

  `multilinear_eval::<K>` as the image has it (index 59: its one call site's sizes compiled in, the table's two `K`s
  in `a1`, `a2` and the point's one `E` in `a3`, `a4`) writes `Model.multilinearEvalRust` of them at its slot
  (`total : FnT`, postcondition `Spec.Multilinear.MultilinearEvalKV.Post`): `MultilinearEvalKT.total`'s run with
  values. The buffer holds the two `K`s as `E`s (`IInvF`), `Scaler::new` and `Scaler::mul` are their functional
  total contracts (`MultilinearEvalEW.newVal`, `mulVal`), and the one fold is `MultilinearEvalEW.step_pair`. The
  Model's size check passes for these sizes (`eval_eq`), so the post names the `Ok` case; it is stated through
  `ResultEAt` of the Model's `Option`, both cases.

  ## Main definitions

  * `FnT`, `specW`, `IInvF`

  ## Main results

  * `eval_eq`, `ofT`, `fin_okF`, `mid_okF`, `entry_okF`, `total`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalKT
import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Vals
import Rv64mc.Spec.Multilinear.MultilinearEvalKV
import Rv64mc.Proof.Field.ResultEOk
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Multilinear.MultilinearEvalKW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Multilinear.Scaler (ScalerAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (Buf)
open Rv64mc.Proof.Multilinear.MultilinearEvalKT
open Rv64mc.Proof.Multilinear.MultilinearEvalEW (mulVal newVal sAtS step_pair)
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalK (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The functional total contract of `multilinear_eval::<K>`**: from `MultilinearEvalKT.PreT`, the slot holds
    `Model.multilinearEvalRust` of the two `K`s and the point (`MultilinearEvalKV.Post`). -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

theorem limbs_eNew (x : BitVec 64) : Model.limbs (Model.eNew x) = (x, 0#64) := by
  rw [Model.eNew, Model.limbs_ofK, BF64.toBitVec_ofBitVec]

/-- **The Model's value for two entries and one coordinate**: the size check passes, and the one fold. -/
theorem eval_eq (a z r : E) :
    Model.multilinearEvalRust [a, z] [r] = some (a + (Model.Scaler.new r 1).mul (a + z)) := by
  rw [MultilinearEvalEW.eval_eq (by simp)]
  simp [MultilinearEvalEW.curT, Model.mlePass, Model.mleStep]

/-- The inner loop's head with values: `IInv`, the buffer's two `E`s (`K(a1)`, `K(a2)`), the scaler of the point. -/
def IInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  IInv env ret top regs m q R M ∧ M.getMem q = regs .x11 ∧ M.getMem (q + 8#64) = 0#64 ∧
    M.getMem (q + 16#64) = regs .x12 ∧ M.getMem (q + 24#64) = 0#64 ∧
    ScalerAt env M (top + 18446744073709551496#64) (Model.Scaler.new (Model.ofLimbsW (regs .x13, regs .x14)) 1)

set_option rv_sym.heap true in
/-- **The inner loop's one pass and the result, with values**: `KT.fin_ok`'s run, `Scaler::mul` by its functional
    contract, the slot `Ok` of the fold. -/
theorem fin_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 128 + needM ≤ need) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} (hB : Buf env m q 2) :
    ∀ R M, IInvF env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, v0, v8, v16, v24, hSc⟩
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hM, hnx, hS⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hwq := hB.2.1.lt
  have hR : R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 1#64 ∧ R .x23 = 0#64 ∧
    R .x22 = q ∧ R .x21 = q + 16#64 ∧ R .x24 = q + 16#64 ∧ R .x20 = 0#64 ∧ R .x27 = regs .x27 :=
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.1⟩
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hSc' : True → _ := fun _ => hSc
  clear hI hM hSc
  rv_introT hR
  rv_symT hp through [118] with [hL, hlim, hS] using
    [mulVal hmul (Model.Scaler.new (Model.ofLimbsW (regs .x13, regs .x14)) 1)]
  -- the scaler, at `Scaler::mul`'s call
  · have e : top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
    rcases hS with h | ⟨hv, hl⟩
    · exact .inl h
    · exact .inr ⟨hv, by rw [Runtime.VecHdrT.vecLen_eq, e] at hl; exact hl⟩
  · refine sAtS.mpr ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact hSc' trivial
  all_goals have hM := hpack.down
  · exact hM.2.2.2.1
  · have hl := hwS.lt
    obtain ⟨hM1, -⟩ := call_back hret1_14 keep1_1 hret1_18 hret1_15 hlim hM
    have hnx1 : q.toNat + 32 ≤ (env.next m1).toNat := by have := hret1_14.1; omega
    obtain ⟨hM2, hn2, -⟩ := store1 (a := q) (v := r1 .x10 ^^^ M.getMem q) hM1 hlim hB hnx1 (by omega) (by omega)
    obtain ⟨hM3, -, -⟩ := store1 (a := q + 8#64) (v := r1 .x11 ^^^ M.getMem (q + 8#64)) hM2 hlim hB
      (by rw [hn2]; exact hnx1) (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
    have hM4 := hM3.out (a := regs .x10) (v := 0#64) (by omega) hwS hoS ⟨Nat.le_refl _, by omega⟩
    have hM5 := hM4.out (a := regs .x10 + 8#64) (v := r1 .x10 ^^^ M.getMem q) (by omega) hwS hoS
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have hM6 := hM5.out (a := regs .x10 + 16#64) (v := r1 .x11 ^^^ M.getMem (q + 8#64)) (by omega) hwS hoS
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    rw [hret1_16, hret1_17] at hM6
    obtain ⟨-, -, -, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := hM
    refine ⟨?_, hM6.1, hM6.2.2.1, ?_⟩
    · simp only [AbiRegs, Tactic.rf]
      exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, trivial⟩
    · have hpr := step_pair (a := Model.eNew (regs .x11)) (z := Model.eNew (regs .x12))
        (s := Model.Scaler.new (Model.ofLimbsW (regs .x13, regs .x14)) 1) (w0 := M.getMem q)
        (w1 := M.getMem (q + 8#64)) (w2 := M.getMem (q + 16#64)) (w3 := M.getMem (q + 24#64))
        (by rw [v0, limbs_eNew]) (by rw [v8, limbs_eNew]) (by rw [v16, limbs_eNew]) (by rw [v24, limbs_eNew]) rfl rfl
      show ResultEAt _ _ _
      rw [eval_eq]
      exact Field.res_ok hl (by rw [hpr.1, hpr.2])

set_option rv_sym.heap true in
/-- **The table copied and the scaler built, with values** (from instruction 64): `KT.mid_ok`'s run, the two `K`s
    (`x21`, `x20`) stored as `E`s, `Scaler::new` of the point (`x19`, `x18`) by its functional contract, then
    `fin_okF`. -/
theorem mid_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM : Nat} (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} (hB : Buf env m q 2) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x8 = regs .x10 → R .x23 = 0#64 → R .x22 = q →
      R .x27 = regs .x27 → R .x21 = regs .x11 → R .x20 = regs .x12 → R .x19 = regs .x13 → R .x18 = regs .x14 →
      Mem env ret top regs m M → q.toNat + 32 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h8 h23 h22 h27 h21 h20 h19 h18 hM hnx
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hwq := hB.2.1.lt
  have hfq := hB.1
  have hR : R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x23 = 0#64 ∧ R .x22 = q ∧
    R .x27 = regs .x27 ∧ R .x21 = regs .x11 ∧ R .x20 = regs .x12 ∧ R .x19 = regs .x13 ∧ R .x18 = regs .x14 :=
    ⟨h2, h8, h23, h22, h27, h21, h20, h19, h18⟩
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  clear hM
  rv_introT hR
  rv_symT hp stop [118] with [hL, hlim] using [newVal hnew]
  have hM := hpack.down
  have e8 := toNat_add_ofNat (a := q) (k := 8) (by omega)
  have e16 := toNat_add_ofNat (a := q) (k := 16) (by omega)
  have e24 := toNat_add_ofNat (a := q) (k := 24) (by omega)
  obtain ⟨hA1, hn1, -⟩ := store1 (a := q) (v := regs .x11) hM hlim hB hnx (by omega) (by omega)
  obtain ⟨hA2, hn2, -⟩ := store1 (a := q + 8#64) (v := 0#64) hA1 hlim hB (by rw [hn1]; exact hnx) (by omega)
    (by omega)
  obtain ⟨hA3, hn3, -⟩ := store1 (a := q + 16#64) (v := regs .x12) hA2 hlim hB (by rw [hn2, hn1]; exact hnx)
    (by omega) (by omega)
  obtain ⟨hA4, hn4, -⟩ := store1 (a := q + 24#64) (v := 0#64) hA3 hlim hB (by rw [hn3, hn2, hn1]; exact hnx)
    (by omega) (by omega)
  have e : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, Spec.Multilinear.Scaler.NewOut (updReg (Tactic.rf (R .x0) L.s2.hi (top + 18446744073709551488#64)
      (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (regs .x10) (2#64) (top + 18446744073709551496#64) (regs .x13)
      (regs .x14) (1#64) (R .x14) (R .x15) (R .x16) (R .x17) (regs .x14) (regs .x13) (1#64) (regs .x11) q (0#64)
      (R .x24) (R .x25) (R .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 184#64))
      ((((M.setMem q (regs .x11)).setMem (q + 8#64) 0#64).setMem (q + 16#64) (regs .x12)).setMem (q + 24#64) 0#64)
      a → top.toNat - 120 ≤ a.toNat ∧ a.toNat < top.toNat - 96 := fun a ha => by
    simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at ha
    omega
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hM1, -⟩ := hA4.call_at (K := 96) (F := 128) slots (by omega) hlim e128 hret1_14
    (fun a ha => by have := hout a ha; omega) keep1_1 hret1_19 hret1_15
  have hS : ScalerMulSafeT.ScalerOk env m1 (top + 18446744073709551496#64) :=
    .inl (hret1_16 (by decide)).1
  have kq : ∀ a : Word, a.toNat < (env.next M).toNat →
      m1.getMem a = ((((M.setMem q (regs .x11)).setMem (q + 8#64) 0#64).setMem (q + 16#64) (regs .x12)).setMem
        (q + 24#64) 0#64).getMem a := fun a ha =>
    keep1_2 a (.inl (by rw [hn4, hn3, hn2, hn1]; exact ha)) fun h => by have := hout a h; omega
  have n : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h => Tactic.ne_of_toNat h
  refine fin_okF env p i L hp hL hnM hmul hk hstop hstk hal hW hwS haS hoS hB _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1, by
      have := hret1_14.1; rw [hn4, hn3, hn2, hn1] at this; omega, hS⟩, ?_, ?_, ?_, ?_, hret1_18⟩
  · rw [kq q (by omega), MachineState.getMem_setMem_ne (n _ _ (by omega)),
      MachineState.getMem_setMem_ne (n _ _ (by omega)), MachineState.getMem_setMem_ne (n _ _ (by omega)),
      MachineState.getMem_setMem_eq]
  · rw [kq _ (by omega), MachineState.getMem_setMem_ne (n _ _ (by omega)),
      MachineState.getMem_setMem_ne (n _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [kq _ (by omega), MachineState.getMem_setMem_ne (n _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [kq _ (by omega), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **After the prologue, with values** (instruction 26): `KT.entry_ok`'s run, the arguments carried, then
    `mid_okF`. -/
theorem entry_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needN needM needH : Nat} (hnA : 128 + needA ≤ need)
    (hnR : 128 + needR ≤ need) (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need) (hnH : 128 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env Spec.Multilinear.MultilinearEvalKV.Post (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x10 = regs .x10 → R .x27 = regs .x27 →
      R .x11 = regs .x11 → R .x12 = regs .x12 → R .x13 = regs .x13 → R .x14 = regs .x14 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 26, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h27 h11 h12 h13 h14 hM
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551488#64 ∧ R .x10 = regs .x10 ∧ R .x27 = regs .x27 ∧
    R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 :=
    ⟨h2, h10, h27, h11, h12, h13, h14⟩
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  clear hM
  rv_introT hR
  rv_symT hp stop [64] with [hL, hlim] using [hac, hhe, hres]
  all_goals
    have hM := hpack.down
    have hge := hW.next_ge
    obtain ⟨hcap, hptr, hnx3⟩ := hdr3 (X := m1) (a := 2#64) (b := r1 .x10) (c := 0#64) hlim
  -- the header a vector's, for `reserve`
  · rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; simp only [BitVec.toNat_ofNat] at hret1_18 ⊢; omega
  · rw [hcap]; decide
  · rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; simp only [BitVec.toNat_ofNat] at hret1_18 ⊢; omega
  · rw [hcap]; decide
  -- `reserve` found the room: `mid_ok`
  · have e0 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
    have e1 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have e2 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
    have hM1 := (call_back hret1_14 keep1_1 hret1_19 hret1_15 hlim hM).1
    have hM2 := ((hM1.slot (F := 128) (a := top + 18446744073709551496#64) (v := 2#64) slots hlim (by omega)
      (by omega)).1.slot (F := 128) (a := top + 18446744073709551504#64) (v := r1 .x10) slots hlim (by omega)
      (by omega)).1.slot (F := 128) (a := top + 18446744073709551512#64) (v := 0#64) slots hlim (by omega)
      (by omega)
    have hA : top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
    have hB8 : top + 18446744073709551496#64 + 8#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
    have r0 : (((m1.setMem (top + 18446744073709551496#64) 2#64).setMem (top + 18446744073709551504#64)
        (r1 .x10)).setMem (top + 18446744073709551512#64) 0#64).getMem (top + 18446744073709551512#64) = 0#64 :=
      MachineState.getMem_setMem_eq
    have hlen3 : m3.getMem (top + 18446744073709551512#64) = 0#64 := by
      have h := hret3_16
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, hA, r0] at h
      exact h
    have hroom := hret3_17 (by
      rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, hA, r0, MachineState.getMem_setMem_ne
        (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_eq]
      decide)
    have hptr3 : m3.getMem (top + 18446744073709551504#64) = r1 .x10 := by
      have h := hroom.2
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, hB8, MachineState.getMem_setMem_ne
        (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq] at h
      exact h
    obtain ⟨hM3, -⟩ := hM2.1.call_at (K := 96) (F := 128) slots (by omega) hlim (by tn) hret3_14
      (fun a ha => grow_out (by omega) (by
        simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha))
      keep3_1 hret3_25 hret3_15
    have hnm3 := hret3_14.1
    rw [hnx3] at hnm3
    simp only [BitVec.toNat_ofNat] at hret1_18
    have hBuf : Buf env m (r1 .x10) 2 :=
      ⟨by omega, .inl ⟨by omega, by have := hret1_14.2.1; omega⟩, hret1_17⟩
    exact mid_okF env p i L hp hL hnN hnM hnew hmul hk hstop hstk hal hW hwS haS hoS hBuf _ _ rfl rfl
      hlen3 hptr3 rfl rfl rfl rfl rfl hM3 (by omega)

set_option rv_sym.heap true in
/-- **`multilinear_eval::<K>` writes the Model's value**: the prologue, then `entry_okF`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needN needM needH : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need) (hnH : 128 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) :
    FnT env p i need := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [26] with [hL]
  rw [hpre_2] at hpre_8
  refine entry_okF env p i L hp hL hnA hnR hnN hnM hnH hac hres hnew hmul hhe hk hstop hpre_3 hpre_10
    hpre_11 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩ _ _ rfl rfl rfl rfl rfl rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Multilinear.MultilinearEvalKW

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalKW.total' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalKW.total
