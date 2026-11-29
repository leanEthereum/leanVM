/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW

  `verifier::multilinear::multilinear_eval::<E>(mle, point)` computes `Model.multilinearEvalRust` (`FnT`): from
  `MultilinearEvalET.PreT` and `MultilinearEvalE.Pre` (the table and the point, slices of the heap), it ends with
  `MultilinearEvalE.Post` (the slot holds `Ok` of the value, or `Err` where the sizes are refused), writing at most
  the slot, or the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  `MultilinearEvalET`'s cuts are kept, each invariant the first conjunct of its `…W` (`Copy`, `Outer`, `Inner`): the
  heap is kept from the entry (`HeapKept`), so the table and the point are read from the entry's memory; the buffer
  holds the table copied so far, then the table after the coordinates so far (`curT`), each pass folding it in place
  (`stepJ`); `Scaler::new` and `Scaler::mul` are their functional total contracts (`ScalerNewT.specT`, which rests on
  `Scaled::new`'s partial contract, and `ScalerMulT.mulSpecT`). The sizes check as the code computes it is
  `check_eq`.

  ## Main definitions

  * `PreF`, `FnT`, `specW`, `ExtraS`

  ## Main results

  * `check_eq`, `err_okW`, `entry_okW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Copy
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Spec.Multilinear.MultilinearEvalE (Pre Post)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.MultilinearEvalET
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The precondition: `MultilinearEvalET.PreT` and `MultilinearEvalE.Pre`. -/
def PreF (env : Env) (mle pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Pre env mle pt regs m

/-- **`multilinear_eval::<E>`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, HoldsT env p i need (PreF env mle pt) (Post mle pt) (SretOut 24) (Stop := AbortStop)

/-- **`multilinear_eval::<E>`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, HoldsW env p i need (PreF env mle pt) (Post mle pt) (SretOut 24)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun mle pt => (h mle pt).holds_abort_code

/-- **The sizes check as the code computes it**: its `and` is `0` exactly where `point.len() < 64` and
    `mle.len() == 1 << point.len()` fail. -/
theorem check_eq (a b : Word) :
    (BinOp.ult.eval b 64#64 &&& BinOp.ult.eval (a ^^^ 1#64 <<< (b &&& 63#64).toNat) 1#64 = 0#64) ↔
      ¬ (b.toNat < 64 ∧ a.toNat = 2 ^ b.toNat) := by
  simp only [BinOp.eval, BitVec.ult, decide_eq_true_eq]
  by_cases hb : b.toNat < 64
  · have hb63 : (b &&& 63#64).toNat = b.toNat := by
      rw [BitVec.toNat_and, show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hx : (1#64 <<< b.toNat).toNat = 2 ^ b.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64 : Word).toNat = 1 from rfl, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hb)
    rw [hb63]
    have h64 : b.toNat < (64#64 : Word).toNat := hb
    rw [ite_eq_left h64]
    by_cases ha : a.toNat = 2 ^ b.toNat
    · have hz : a ^^^ 1#64 <<< b.toNat = 0#64 := by
        have : a = 1#64 <<< b.toNat := BitVec.eq_of_toNat_eq (by rw [hx, ha])
        rw [this, BitVec.xor_self]
      rw [hz, ite_eq_left (by decide)]
      simp [hb, ha]
    · have hz : ¬ (a ^^^ 1#64 <<< b.toNat).toNat < (1#64 : Word).toNat := by
        intro h
        have h0 : a ^^^ 1#64 <<< b.toNat = 0#64 := BitVec.eq_of_toNat_eq (by simp at h ⊢; omega)
        have : a = 1#64 <<< b.toNat := by
          have := congrArg (· ^^^ 1#64 <<< b.toNat) h0
          simpa [BitVec.xor_assoc] using this
        exact ha (by rw [this, hx])
      rw [ite_eq_right hz]
      simp [ha]
  · have h64 : ¬ b.toNat < (64#64 : Word).toNat := hb
    rw [ite_eq_right h64]
    simp [hb]

set_option rv_sym.heap true in
/-- **The sizes refused, with values** (instruction 232): `Err` into the slot, the epilogue, the return. -/
theorem err_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {mle pt : List E} (hnone : Model.multilinearEvalRust mle pt = none)
    (hk : ∀ r' m', HoldsT.post env (PostS mle pt) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 → R .x8 = regs .x10 → R .x12 = 8#64 → R .x10 = 0#64 →
      R .x11 = 1#64 → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h8 h12 h10 h11 hM
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x12 = 8#64 ∧ R .x10 = 0#64 ∧
    R .x11 = 1#64 ∧ Mem env ret top regs m M := ⟨h2, h8, h12, h10, h11, hM⟩
  have hl := hwS.lt
  have hM2 := (hM.out (a := regs .x10 + 8#64) (v := 0#64) (by omega) hwS hoS
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩).out
    (a := regs .x10) (v := 1#64) (by omega) hwS hoS ⟨Nat.le_refl _, by omega⟩
  rv_introT hR
  rv_symT hp with [hlim]
  · exact hM2.1
  · rw [postS]
    unfold Post
    rw [hnone]
    simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, Layouts.ResultE.Err.f0,
      Layouts.ResultUnit.Ok.tag, BitVec.add_zero]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    refine ⟨by simp, ?_⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [show regs .x10 + BitVec.ofNat 64 8 = regs .x10 + 8#64 from rfl, e8]; omega))]
    simp

set_option rv_sym.heap true in
/-- **After the prologue, with values** (instruction 28): the sizes checked (else `Err`), the buffer allocated, the
    header built, `reserve`, then the copy loop. -/
theorem entry_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 160 + needA ≤ need) (hnH : 160 + needH ≤ need)
    {needR : Nat} (hnR : 160 + needR ≤ need) (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Aborts env p L.handleError.idx needH) {needN needM needP : Nat} (hnN : 160 + needN ≤ need)
    (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.specT env p L.new.idx needN)
    (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {mle pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostS mle pt) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hmle : SliceE env (regs .x11) (regs .x12)) (hpt : SliceE env (regs .x13) (regs .x14))
    (hmv : SliceArgs EListAt m (regs .x11) (regs .x12) (mle.map Model.limbs))
    (hml : env.Live m (regs .x11) (Layouts.E.byteSize * mle.length))
    (hpv : SliceArgs EListAt m (regs .x13) (regs .x14) (pt.map Model.limbs))
    (hpl : env.Live m (regs .x13) (Layouts.E.byteSize * pt.length)) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → R .x12 = regs .x12 →
      R .x13 = regs .x13 → R .x14 = regs .x14 → Mem env ret top regs m M → HeapKept env m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 h12 h13 h14 hM hHK
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 := ⟨h2, h10, h11, h12, h13, h14⟩
  have hpack : PLift (Mem env ret top regs m M ∧ SliceE env (regs .x11) (regs .x12) ∧ env.Owned m top (regs .x10) 24 ∧
    InWin env (regs .x10) 24) := ⟨⟨hM, hmle, hoS, hwS⟩⟩
  have hcode := hM.2.1
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  -- the sizes as numbers
  have hmb := hmv.2.1
  have hpb := hpv.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hmb hpb
  have hmn : (regs .x12).toNat = mle.length := by
    rw [hmv.1, BitVec.toNat_ofNat, List.length_map]; exact Nat.mod_eq_of_lt (by omega)
  have hpn : (regs .x14).toNat = pt.length := by
    rw [hpv.1, BitVec.toNat_ofNat, List.length_map]; exact Nat.mod_eq_of_lt (by omega)
  have hX : True → _ := fun _ => And.intro hHK (And.intro hmv.2 hpv.2)
  clear hM hmle hoS hwS hHK hmv hpv
  rv_introT hR
  rv_symT hp stop [92, 232] with [hL, hlim] using [hac, hhe, hres]
  all_goals obtain ⟨hM, hmle, hoS, hwS⟩ := hpack.down
  all_goals obtain ⟨hHK, hmv, hpv⟩ := hX trivial
  -- the sizes refused
  · have hnone : Model.multilinearEvalRust mle pt = none := by
      rw [Model.multilinearEvalRust, ite_eq_right]
      rw [← hmn, ← hpn]
      exact (check_eq _ _).mp hc
    exact err_okW env p i L hp hnone hk hstk (by omega) hal hW hwS haS hoS _ _ rfl rfl rfl rfl rfl hM
  all_goals
    have hN : (regs .x12).toNat ≠ 0 := by first | exact n_ne hc | exact n_ne hc_1
    obtain ⟨hwa, haa⟩ := hmle.resolve_left hN
    have hwl := hwa.lt
    have hwa' := hwa
    unfold InWin at hwa'
    have := hW.heapEnd_le
    have h16 := shl4 (x := regs .x12) (by omega)
  -- `alloc`'s size
  · rw [h16]; omega
  all_goals
    have hge := hW.next_ge
    obtain ⟨hcap, hptr, hnx3⟩ := hdr3 (X := m1) (a := regs .x12) (b := r1 .x10) (c := 0#64) hlim
  -- the header a vector's, for `reserve`
  any_goals
    first
    | (rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; omega)
    | (simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hcap]; omega)
  -- `reserve` found the room: the copy loop from the first element
  · have hsz : pt.length < 64 ∧ mle.length = 2 ^ pt.length := by
      rw [← hmn, ← hpn]
      exact not_not.mp ((check_eq _ _).not.mp hc_1)
    have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
    have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have hM1 := (call_back hret1_14 keep1_1 hret1_19 hret1_15 hlim hM).1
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
      keep3_1 hret3_25 hret3_15
    have hnm3 := hret3_14.1
    rw [hnx3] at hnm3
    have hBuf : Buf env m (r1 .x10) (regs .x12).toNat :=
      ⟨by omega, .inl ⟨by omega, by have := hret1_14.2.1; omega⟩, hret1_17⟩
    have hwq := hBuf.2.1.lt
    have hn1 : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    have hHK3 : HeapKept env m m3 := by
      have h1 := Rv64mc.Proof.Transcript.HeapKept.trans hHK
        (Rv64mc.Spec.Transcript.HeapKept.of_frame hret1_14 hnxM fun _ h => h.elim)
      refine Rv64mc.Proof.Transcript.HeapKept.trans ?_ (Rv64mc.Spec.Transcript.HeapKept.of_frame hret3_14 ?_ ?_)
      · exact Rv64mc.Proof.Transcript.heapKept_store (Rv64mc.Proof.Transcript.heapKept_store
          (Rv64mc.Proof.Transcript.heapKept_store h1 (by omega) le_rfl hn1) (by omega) le_rfl hn1) (by omega) le_rfl hn1
      · rw [hnx3]; exact hret1_14.2.1
      · intro b hb
        have := grow_out (top := top) (b := b) (by omega) (by
          simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hb)
        rw [hnx3]
        have := hret1_14.2.1
        omega
    refine copy_okW env p i L hp hstk (by omega) hal hW hBuf hwa haa hmv
      (by rw [hmn]; exact hml) hmn.symm
      (after_okW env p i L hp hL hnN hnM hnP hnew hmul hpanic hsz hpv hpl hpn hk hstop hstk hal hW hwS haS hoS hpt
        hBuf hmn.symm)
      (regs .x12).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by omega, le_rfl, hM3, by omega⟩, hHK3, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact hptr3
    · rw [hlen3, BitVec.zero_add]
    · rw [toNat_add_ofNat (by omega)]
    · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), h16]; omega
    · rw [hlen3, hptr3, BitVec.zero_shiftLeft, BitVec.zero_add, toNat_add_ofNat (by omega)]
    · rw [Nat.sub_self, List.take_zero]
      exact ⟨by simpa using (r1 .x10).isLt, nofun⟩

/-- `MultilinearEvalE.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (mle pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env mle pt regs m

theorem extraS {env : Env} {mle pt : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env mle pt regs m ↔ Pre env mle pt regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`, to `PostS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needN needM needP needH : Nat} (hnA : 160 + needA ≤ need)
    (hnR : 160 + needR ≤ need) (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need)
    (hnH : 160 + needH ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH)
    (mle pt : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env mle pt regs m) (PostS mle pt) (SretOut 24)
      (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [28] with [hL]
  rw [hpre_2] at hpre_8
  obtain ⟨-, hmv, hml, hpv, hpl⟩ := extraS.mp hpre_12
  refine entry_okW env p i L hp hL hnA hnH hnR hres hac hhe hnN hnM hnP hnew hmul hpanic hk hstop hpre_3 hpre_13
    hpre_14 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 hmv hml hpv hpl _ _ rfl rfl rfl rfl rfl rfl ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    repeat (refine Rv64mc.Proof.Transcript.heapKept_store ?_ (by tn) le_rfl hpre_5)
    exact Rv64mc.Proof.Transcript.heapKept_refl

/-- **`multilinear_eval::<E>` computes `Model.multilinearEvalRust`** into the slot, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needN needM needP needH : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnH : 160 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    FnT env p i need := fun mle pt =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnR hnN hnM hnP hnH hal hres hnew hmul hpanic hhe mle pt)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hs⟩, h5⟩ => ⟨⟨h1, h2, h3, postS.mp hs⟩, h5⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Multilinear.MultilinearEvalEW

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalEW.total' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalEW.total
