/-
  Rv64mc.Proof.Multilinear.MultilinearEvalKT

  `verifier::multilinear::multilinear_eval::<K>` as the image has it (index 59) is total (`specT`): the compiler
  specialized it to its one caller's sizes, a table of two `K`s passed by value (`a1`, `a2`) and a point of one `E`
  passed by value (`a3`, `a4`), so the size check and the point loop are gone. From a result's slot of `24` bytes
  owned, in a window and 8-byte aligned (`a0`), it returns writing at most the slot besides what it allocates
  (`SretOut`), or the run ends with `a0 = 2` where `alloc`, `handle_error`, `reserve`, `Scaler::new`, `Scaler::mul`
  or a bounds check does. Safety only: the result's value is owed. The partial contract
  (`Spec/Multilinear/MultilinearEvalK.lean`, class C, never proved) reads the table and the point as slices, which this
  template does not: its precondition is not used here.

  The table is copied into a fresh vector of capacity `2` (`alloc`, then `reserve`, which finds the room),
  `Scaler::new` builds the scaler in the frame (where the vector's header was), and the one pass of the inner loop
  folds `cur[0]`, `cur[1]` into `cur[0]` through `Scaler::mul` (`ScalerMulSafeT.safeT`). With every value a literal
  its two bounds checks are never taken, so `panic_bounds_check` is not a callee's contract here. Cut after the header
  is read back (instruction 64, `mid_ok`) and at the inner loop's head (instruction 118, `fin_ok`); the loop's one
  pass is stepped with every value a literal, so no measure is needed.

  ## Main definitions

  * `PreT`, `specT`, `Mem`

  ## Main results

  * `fin_ok`, `mid_ok`, `entry_ok`, `total`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalET
import Rv64mc.Gen.Tmpl.Verifier.Multilinear.MultilinearEvalK

namespace Rv64mc.Proof.Multilinear.MultilinearEvalKT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (Buf n_ne shl4)
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalK (Link tmpl)

/-- The total precondition: the result's slot (`24` bytes) in a window, 8-byte aligned, owned. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24

/-- **The total contract of `multilinear_eval::<K>`**: from `PreT` it returns, writing at most the slot
    (`SretOut`), or ends the run with `a0 = 2`. It does not state the result. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (SretOut 24) (Stop := AbortStop)

/-- The saved slots' offsets from `top`: `top - 8` (the return address) down to `top - 96` (`s10`). -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64]

/-- What every part keeps of memory: `SavedT.MemOk` writing at most the slot, with the twelve saved registers'
    slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (SretOut 24 regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
      regs .x26] m M

/-- The saved slots lie in the `96` bytes below `top`. -/
theorem slots : SlotsIn 96 offs := slots_le

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Mem` across a store into the slot**. -/
theorem Mem.out {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hw : InWin env (regs .x10) 24) (ho : env.Owned m top (regs .x10) 24) (ha : InRange (regs .x10) 24 a) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hl := hw.lt
  have hnx := hM.1.1
  have hnx' := hM.1.2.1
  have hna : a ≠ env.nextAddr := hw.ne_next ha.1 ha.2
  refine ⟨Tactic.frame_out hM.1 ha hna, by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 96) (by omega) (fun x h1 h2 => ?_) slots⟩
  · unfold InWin at hw; unfold InRange at ha; rcases hw with h | h <;> omega
  · unfold InRange at ha
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases ho.1 with h | h <;> omega))

/-- **`Mem` across a callee** writing nothing of the caller's, from the stack pointer `top - 128`; every word of the
    frame kept. -/
theorem call_back {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hf : env.Frame (top + 18446744073709551488#64) (fun _ => False) M X)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → X.getMem a = M.getMem a) (hc : X.code = M.code)
    (hs : env.Static X) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hM : Mem env ret top regs m M) :
    Mem env ret top regs m X ∧ ∀ a : Word, top.toNat - 128 ≤ a.toNat → X.getMem a = M.getMem a :=
  hM.call_below slots (by omega) hlim (by tn) hf hk hc hs

/-- **A store into the buffer** (`32` bytes at `q`, allocated since the entry, below `NEXT`): `Mem`, `NEXT`, and every
    word from `stackLimit` up kept. -/
theorem store1 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {q a v : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (hB : Buf env m q 2) (hnx : q.toNat + 32 ≤ (env.next M).toNat)
    (ha : q.toNat ≤ a.toNat) (ha' : a.toNat + 8 ≤ q.toNat + 32) :
    Mem env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M ∧
      ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → (M.setMem a v).getMem b = M.getMem b := by
  have hlay := env.layout
  obtain ⟨hfq, hle, -⟩ := hB
  have hnxM := hM.1.2.1
  have h1 := hM.fresh (a := a) (v := v) slots (by omega) (by omega) (by omega)
  exact ⟨h1.1, h1.2, fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))⟩

/-- The inner loop's head (instruction 118), its one pass ahead: the stack pointer, the slot's address `x8`, the
    countdown `x19 = 1` and its end `x23 = 0`, the buffer `x22 = q` and its cursors `x21 = x24 = q + 16`, `x20 = 0`;
    `Mem`, the buffer below `NEXT`, the scaler `ScalerOk`. -/
def IInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 1#64 ∧ R .x23 = 0#64 ∧ R .x22 = q ∧
    R .x21 = q + 16#64 ∧ R .x24 = q + 16#64 ∧ R .x20 = 0#64 ∧ R .x27 = regs .x27 ∧ Mem env ret top regs m M ∧
    q.toNat + 32 ≤ (env.next M).toNat ∧ ScalerMulSafeT.ScalerOk env M (top + 18446744073709551496#64)

set_option rv_sym.heap true in
/-- **The inner loop's one pass and the result**: `cur[0]` and `cur[1]` read, `Scaler::mul` of their sum, `cur[0]`
    stored, then `cur[0]` into the slot as `Ok`, the epilogue, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 128 + needM ≤ need) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} (hB : Buf env m q 2) :
    ∀ R M, IInv env ret top regs m q R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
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
  clear hI hM
  rv_introT hR
  rv_symT hp through [118] with [hL, hlim, hS] using [hmul]
  -- the scaler, at `Scaler::mul`'s call
  · have e : top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
    rcases hS with h | ⟨hv, hl⟩
    · exact .inl h
    · exact .inr ⟨hv, by rw [Runtime.VecHdrT.vecLen_eq, e] at hl; exact hl⟩
  all_goals have hM := hpack.down
  · exact hM.2.2.2.1
  · have hl := hwS.lt
    obtain ⟨hM1, -⟩ := call_back hret1_14 keep1_1 hret1_16 hret1_15 hlim hM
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
    obtain ⟨-, -, -, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := hM
    refine ⟨?_, hM6.1, hM6.2.2.1, trivial⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, trivial⟩

set_option rv_sym.heap true in
/-- **The table copied and the scaler built** (from instruction 64, the header read back: length `x23 = 0`, buffer
    `x22 = q`): the two `K`s stored as `E`s, `Scaler::new` into the frame, up to the inner loop's head. -/
theorem mid_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM : Nat} (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} (hB : Buf env m q 2) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x8 = regs .x10 → R .x23 = 0#64 → R .x22 = q →
      R .x27 = regs .x27 → Mem env ret top regs m M → q.toNat + 32 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h8 h23 h22 h27 hM hnx
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hwq := hB.2.1.lt
  have hfq := hB.1
  have hR : R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x23 = 0#64 ∧ R .x22 = q ∧
    R .x27 = regs .x27 := ⟨h2, h8, h23, h22, h27⟩
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  clear hM
  rv_introT hR
  rv_symT hp stop [118] with [hL, hlim] using [hnew]
  have hM := hpack.down
  have e8 := toNat_add_ofNat (a := q) (k := 8) (by omega)
  have e16 := toNat_add_ofNat (a := q) (k := 16) (by omega)
  have e24 := toNat_add_ofNat (a := q) (k := 24) (by omega)
  obtain ⟨hA1, hn1, -⟩ := store1 (a := q) (v := R .x21) hM hlim hB hnx (by omega) (by omega)
  obtain ⟨hA2, hn2, -⟩ := store1 (a := q + 8#64) (v := 0#64) hA1 hlim hB (by rw [hn1]; exact hnx) (by omega)
    (by omega)
  obtain ⟨hA3, hn3, -⟩ := store1 (a := q + 16#64) (v := R .x20) hA2 hlim hB (by rw [hn2, hn1]; exact hnx) (by omega)
    (by omega)
  obtain ⟨hA4, hn4, -⟩ := store1 (a := q + 24#64) (v := 0#64) hA3 hlim hB (by rw [hn3, hn2, hn1]; exact hnx)
    (by omega) (by omega)
  have e : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  obtain ⟨hM1, -⟩ := hA4.call_at (K := 96) (F := 128) slots (by omega) hlim (by tn) hret1_14
    (fun a ha => by
      simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at ha
      omega)
    keep1_1 hret1_18 hret1_15
  have hS : ScalerMulSafeT.ScalerOk env m1 (top + 18446744073709551496#64) :=
    .inl (hret1_16 (by decide)).1
  exact fin_ok env p i L hp hL hnM hmul hk hstop hstk hal hW hwS haS hoS hB _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1, by have := hret1_14.1; rw [hn4, hn3, hn2, hn1] at this; omega,
      hS⟩

/-- The header the function builds at `top - 120` (capacity, pointer, length), read back, `NEXT` kept. -/
theorem hdr3 {env : Env} {X : MachineState} {top a b c : Word} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) :
    (((X.setMem (top + 18446744073709551496#64) a).setMem (top + 18446744073709551504#64) b).setMem
        (top + 18446744073709551512#64) c).getMem (rvCapAt (top + 18446744073709551496#64)) = a ∧
      (((X.setMem (top + 18446744073709551496#64) a).setMem (top + 18446744073709551504#64) b).setMem
        (top + 18446744073709551512#64) c).getMem (rvPtrAt (top + 18446744073709551496#64)) = b ∧
      env.next (((X.setMem (top + 18446744073709551496#64) a).setMem (top + 18446744073709551504#64) b).setMem
        (top + 18446744073709551512#64) c) = env.next X := by
  have hlay := env.layout
  have e0 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have e1 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  have e2 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  have hc : rvCapAt (top + 18446744073709551496#64) = top + 18446744073709551496#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have hp : rvPtrAt (top + 18446744073709551496#64) = top + 18446744073709551504#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [hp, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]

/-- `reserve`'s `out` (the header's capacity and pointer words at `top - 120`) lies in the frame below the slots. -/
theorem grow_out {top b : Word} (hlim : 128 ≤ top.toNat)
    (h : b = rvCapAt (top + 18446744073709551496#64) ∨ b = rvPtrAt (top + 18446744073709551496#64)) :
    top.toNat - 128 ≤ b.toNat ∧ b.toNat + 96 < top.toNat := by
  have hc : rvCapAt (top + 18446744073709551496#64) = top + 18446744073709551496#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have hp : rvPtrAt (top + 18446744073709551496#64) = top + 18446744073709551504#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have e0 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have e1 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  rw [hc, hp] at h
  rcases h with rfl | rfl <;> omega

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 26): the buffer allocated (`handle_error` on none), the header built,
    `reserve`, the header read back, then `mid_ok`. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needN needM needH : Nat} (hnA : 128 + needA ≤ need)
    (hnR : 128 + needR ≤ need) (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need) (hnH : 128 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x10 = regs .x10 → R .x27 = regs .x27 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 26, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h27 hM
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551488#64 ∧ R .x10 = regs .x10 ∧ R .x27 = regs .x27 := ⟨h2, h10, h27⟩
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
    exact mid_ok env p i L hp hL hnN hnM hnew hmul hk hstop hstk hal hW hwS haS hoS hBuf _ _ rfl rfl
      hlen3 hptr3 rfl hM3 (by omega)

set_option rv_sym.heap true in
/-- **`multilinear_eval::<K>` is total**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needN needM needH : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need) (hnH : 128 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) :
    specT env p i need := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [26] with [hL]
  rw [hpre_2] at hpre_8
  refine entry_ok env p i L hp hL hnA hnR hnN hnM hnH hac hres hnew hmul hhe hk hstop hpre_3 hpre_10
    hpre_11 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩ _ _ rfl rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Multilinear.MultilinearEvalKT

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalKT.total' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalKT.total
