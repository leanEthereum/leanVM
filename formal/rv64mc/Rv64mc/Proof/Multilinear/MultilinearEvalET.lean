/-
  Rv64mc.Proof.Multilinear.MultilinearEvalET

  `verifier::multilinear::multilinear_eval::<E>(mle, point)` is total (`specT`): from a result's slot of `24` bytes
  owned, in a window and 8-byte aligned (`a0`), and the table (`a1`, `a2`) and the point (`a3`, `a4`) slices of `E`s
  (each empty, or in a window and 8-byte aligned, `SliceE`), it returns writing at most the slot besides what it
  allocates (`SretOut`, the partial contract's), or the run ends with `a0 = 2` where `alloc`, `handle_error`,
  `reserve`, `Scaler::new`, `Scaler::mul` or a bounds check does. Safety only: the result's value
  (`Spec/Multilinear/MultilinearEvalE.lean`, `Model.multilinearEvalRust`) is owed. It has no partial proof (class C).

  The table is copied into a fresh vector of its length (`alloc`, then `reserve`, which finds the room); for each
  point coordinate `Scaler::new` builds the scaler in the frame (where the vector's header was) and the inner loop
  folds `cur[2 i]`, `cur[2 i + 1]` into `cur[i]` through `Scaler::mul` (`ScalerMulSafeT.safeT`, from `ScalerOk`, which
  `Scaler::new`'s safety post gives); every index stays below the vector's capacity. Cut at the copy loop's head
  (instruction 92, `copy_ok`), after it (`after_ok`), at the point loop's body (instruction 130, `body_ok`), the inner
  loop's head (instruction 168, `inner_ok`), the point loop's head (instruction 124, `outer_ok`) and the final read
  (instruction 216, `fin_ok`). Loops by `Total.loop`: the elements left, the pairs left, the coordinates left.

  ## Main definitions

  * `SliceE`, `PreT`, `specT`, `Mem`, `Buf`

  ## Main results

  * `fin_ok`, `inner_ok`, `body_ok`, `outer_ok`, `after_ok`, `copy_ok`, `total`
-/

import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Core.AbortStop
import Rv64mc.Spec.Whir.Basic
import Rv64mc.Gen.Tmpl.Verifier.Multilinear.MultilinearEvalE

namespace Rv64mc.Proof.Multilinear.MultilinearEvalET

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

/-- `len` `E`s at `ptr`: none, or in a window and 8-byte aligned. -/
def SliceE (env : Env) (ptr len : Word) : Prop :=
  len.toNat = 0 ∨ (InWin env ptr (16 * len.toNat) ∧ ptr.toNat % 8 = 0)

/-- The total precondition: the result's slot (`24` bytes) in a window, 8-byte aligned, owned; the table and the
    point `SliceE`s. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24 ∧
    SliceE env (regs .x11) (regs .x12) ∧ SliceE env (regs .x13) (regs .x14)

/-- **The total contract of `multilinear_eval::<E>`**: from `PreT` it returns, writing at most the slot (`SretOut`,
    the partial contract's), or ends the run with `a0 = 2`. It does not state the result. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (SretOut 24) (Stop := AbortStop)

/-- The saved slots' offsets from `top`: `top - 8` (the return address) down to `top - 104` (`s11`). -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- What every part keeps of memory: `SavedT.MemOk` writing at most the slot, with the thirteen saved registers'
    slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (SretOut 24 regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
      regs .x26, regs .x27] m M

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104 offs := slots_le

/-- The vector's buffer: `16 N` bytes at `q`, allocated since the entry, in a window, 8-byte aligned. -/
def Buf (env : Env) (m : MachineState) (q : Word) (N : Nat) : Prop :=
  (env.next m).toNat ≤ q.toNat ∧ InWin env q (16 * N) ∧ q.toNat % 8 = 0

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Mem` across a store into the slot**. -/
theorem Mem.out {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat)
    (hw : InWin env (regs .x10) 24) (ho : env.Owned m top (regs .x10) 24) (ha : InRange (regs .x10) 24 a) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hl := hw.lt
  have hnx := hM.1.1
  have hnx' := hM.1.2.1
  have hna : a ≠ env.nextAddr := hw.ne_next ha.1 ha.2
  refine ⟨Tactic.frame_out hM.1 ha hna, by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 104) (by omega) (fun x h1 h2 => ?_) slots⟩
  · unfold InWin at hw; unfold InRange at ha; rcases hw with h | h <;> omega
  · unfold InRange at ha
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases ho.1 with h | h <;> omega))

/-- The final read (instruction 216): the length `x19` at most the capacity `N`, the buffer `q` and the slot's address
    in the frame, `Mem`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ (R .x19).toNat ≤ N ∧
    M.getMem (top + 18446744073709551464#64) = q ∧ M.getMem (top + 18446744073709551472#64) = regs .x10 ∧
    Mem env ret top regs m M

set_option rv_sym.heap true in
/-- **The final read**: none (a bounds check), or `cur[0]` into the slot as `Ok`, the epilogue, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ R M, FInv env ret top regs m q N R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  obtain ⟨-, h19, hq, hs, hM⟩ := id hinv
  rv_introT hinv
  rv_symT hp with [hL, hlim] using [hpanic]
  all_goals
    obtain ⟨hfq, hwq, haq⟩ := hB
    have hN : 1 ≤ N := by
      have : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    have := hwq.lt
  · rw [hq]; simpa using (hwq.dword_add (x := q) (o := 0) (k := 0) hW haq (by omega) (by omega) (by omega)).1
  · rw [hq]; exact (hwq.dword_add (x := q) (o := 0) (k := 8) hW haq (by omega) (by omega) (by omega)).1
  · have hl := hwS.lt
    have o : ∀ k : Nat, k < 24 → SretOut 24 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    rw [hs]
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM.1 (o 8 (by omega))
      (hwS.ne_next_add (o := 8) (by omega))) (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega)))
      (by simpa using o 0 (by omega)) (hwS.ne_next (Nat.le_refl _) (by omega))

/-- The point's coordinates left, `k` of them from `x9` to `x21`, in a window, 8-byte aligned. -/
def Pt (env : Env) (k : Nat) (R : Reg → Word) : Prop :=
  (R .x21).toNat = (R .x9).toNat + 16 * k ∧ 1 ≤ k ∧ InWin env (R .x9) (16 * k) ∧ (R .x9).toNat % 8 = 0

/-- The frame's three words: the buffer `q`, the slot's address, `q + 8`. -/
def Fr (top : Word) (regs : Reg → Word) (q : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551464#64) = q ∧ M.getMem (top + 18446744073709551472#64) = regs .x10 ∧
    M.getMem (top + 18446744073709551480#64) = q + 8#64

/-- The point loop's head (instruction 124), `k` coordinates left from the current one: the stack pointer, the new
    length `x19` at most the capacity, `Pt`, `x24 = q + 16`, `Fr`, `Mem`, the buffer below `NEXT`. -/
def OInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ (R .x19).toNat ≤ N ∧ Pt env k R ∧ R .x24 = q + 16#64 ∧ Fr top regs q M ∧
    Mem env ret top regs m M ∧ q.toNat + 16 * N ≤ (env.next M).toNat

/-- The inner loop's head (instruction 168), `t` of the `h` pairs left: `OInv`'s facts with `x19 = h`, `2 h` at most
    the capacity, the countdown `x25 = x26 + t`, the cursors `x27` (`cur[2 i + 1]`) and `x23` (`cur[i]`, `8` in), the
    scaler `ScalerOk`. -/
def IInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k h t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ (R .x19).toNat = h ∧ 2 * h ≤ N ∧ Pt env k R ∧ R .x24 = q + 16#64 ∧
    Fr top regs q M ∧ Mem env ret top regs m M ∧ q.toNat + 16 * N ≤ (env.next M).toNat ∧
    (R .x26).toNat + t = (R .x25).toNat ∧ 1 ≤ t ∧ t ≤ h ∧
    (R .x27).toNat = q.toNat + 16 + 32 * (h - t) ∧ (R .x23).toNat = q.toNat + 8 + 16 * (h - t) ∧
    ScalerMulSafeT.ScalerOk env M (top + 18446744073709551488#64)

/-- **`Mem` across a callee** writing nothing of the caller's, from the stack pointer `top - 160`; every word of the
    frame kept. -/
theorem call_back {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hf : env.Frame (top + 18446744073709551456#64) (fun _ => False) M X)
    (hk : ∀ a : Word, top + 18446744073709551456#64 ≤ a → X.getMem a = M.getMem a) (hc : X.code = M.code)
    (hs : env.Static X) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hM : Mem env ret top regs m M) :
    Mem env ret top regs m X ∧ ∀ a : Word, top.toNat - 160 ≤ a.toNat → X.getMem a = M.getMem a :=
  hM.call_below slots (by omega) hlim (by tn) hf hk hc hs

/-- **A pair of words stored** at `b - 8` and `b` in the buffer: `Mem`, `Fr`, the scaler's words, `NEXT`. -/
theorem store2 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {q b v w : Word} {N : Nat}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hB : Buf env m q N) (hnx : q.toNat + 16 * N ≤ (env.next M).toNat)
    (hb8 : q.toNat + 8 ≤ b.toNat) (hb : b.toNat + 8 ≤ q.toNat + 16 * N) :
    Mem env ret top regs m ((M.setMem (b + 18446744073709551608#64) v).setMem b w) ∧
      env.next ((M.setMem (b + 18446744073709551608#64) v).setMem b w) = env.next M ∧
      ∀ a : Word, env.stackLimit.toNat ≤ a.toNat →
        ((M.setMem (b + 18446744073709551608#64) v).setMem b w).getMem a = M.getMem a := by
  have hlay := env.layout
  obtain ⟨hfq, hle, -⟩ := hB
  have hw := hle.lt
  have hnxM := hM.1.2.1
  unfold InWin at hle
  have e8 : (b + 18446744073709551608#64).toNat = b.toNat - 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 := hM.fresh (a := b + 18446744073709551608#64) (v := v) slots (by omega) (by rw [e8]; omega)
    (by rw [e8]; omega)
  have h2 := h1.1.fresh (a := b) (v := w) slots (by omega) (by omega) (by rw [h1.2]; omega)
  refine ⟨h2.1, h2.2.trans h1.2, fun a ha => ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hle with h | h <;> omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; rcases hle with h | h <;> omega))]

set_option rv_sym.heap true in
/-- **The inner loop**, from its head: `cur[2 i]` and `cur[2 i + 1]` read, `Scaler::mul` of their sum, `cur[i]`
    stored, then back to the head (one pair fewer) or to the point loop's head. -/
theorem inner_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need)
    (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k h : Nat} (hB : Buf env m q N)
    (hnext : ∀ R M, OInv env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, IInv env ret top regs m q N k h t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInv env ret top regs m q N k h) fun t R M hI ih => ?_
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
    obtain ⟨hM1, hk1⟩ := call_back hret2_14 keep2_1 hret2_16 hret2_15 hlim hM
    have hnx1 : q.toNat + 16 * N ≤ (env.next m2).toNat := by have := hret2_14.1; omega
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
    refine ih (t - 1) _ _ (by omega) ⟨rfl, h19, h2h, hPt, rfl, hFr2, hM2, by rw [hn2]; exact hnx1, ?_, by omega,
      by omega, ?_, ?_, hS2⟩
    all_goals simp only [Tactic.rf]
    · omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the last pair: the point loop's head
  · exact hnext _ _ ⟨rfl, by simp only [Tactic.rf]; omega, hPt, rfl, hFr2, hM2, by rw [hn2]; exact hnx1⟩

/-- `n / 2` as the code computes it. -/
theorem shr1 (x : Word) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The inner loop's countdown end `!(h - 1) + c`, as a number. -/
theorem cnt (a c : Word) (h1 : a.toNat < c.toNat) (h2 : a.toNat < 2 ^ 64 - 1) :
    ((a ^^^ 18446744073709551615#64) + c).toNat = c.toNat - a.toNat - 1 := by
  have e : a ^^^ 18446744073709551615#64 = ~~~a := by
    rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
  rw [e, BitVec.toNat_add, BitVec.toNat_not]; omega

/-- The point loop's body (instruction 130), `k` coordinates left from the current one at `x9`: the current length
    `x18` at most the capacity, and `OInv`'s other facts. -/
def BInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ (R .x18).toNat ≤ N ∧ Pt env k R ∧ R .x24 = q + 16#64 ∧ Fr top regs q M ∧
    Mem env ret top regs m M ∧ q.toNat + 16 * N ≤ (env.next M).toNat

set_option rv_sym.heap true in
/-- **The point loop's body**: the coordinate read, `Scaler::new` into the frame, then the point loop's head (no pair)
    or the inner loop from its first pair. -/
theorem body_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.safeT env p L.new.idx needN)
    (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k : Nat} (hB : Buf env m q N)
    (hnext : ∀ R M, OInv env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInv env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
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
      keep1_1 hret1_18 hret1_15
    simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at hk1
    have hFr1 : Fr top regs q m1 := by
      obtain ⟨f1, f2, f3⟩ := hFr
      exact ⟨(hk1 _ (by tn) (by tn)).trans f1, (hk1 _ (by tn) (by tn)).trans f2,
        (hk1 _ (by tn) (by tn)).trans f3⟩
    have hnx1 : q.toNat + 16 * N ≤ (env.next m1).toNat := by have := hret1_14.1; omega
    have hn2 := shr1 (R .x18)
  -- no pair: the point loop's head
  · exact hnext _ _ ⟨rfl, by simp only [Tactic.rf]; omega, hPt, rfl, hFr1, hM1, hnx1⟩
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
  · refine inner_ok env p i L hp hL hnM hnP hmul hpanic hstop hstk hal hW hB hnext ((R .x18).toNat / 2) _ _
      ⟨rfl, hn2, by omega, hPt, rfl, hFr1, hM1, hnx1, ?_, hh1, le_rfl, ?_, ?_, hS⟩
    all_goals simp only [Tactic.rf]
    · rw [cnt _ _ (by rw [hm1, hc1]; omega) (by rw [hm1]; omega), hc1, hm1]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hFr.2.2, toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **The point loop**, from its head: the next coordinate, then the final read (none left) or the body, whose inner
    loop comes back to the head with one coordinate fewer. -/
theorem outer_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.safeT env p L.new.idx needN)
    (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ k R M, OInv env ret top regs m q N k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInv env ret top regs m q N) fun k R M hI ih => ?_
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
  · exact fin_ok env p i L hp hL hnP hpanic hk hstop hstk hal hW hwS haS hoS hB _ _ ⟨rfl, h19, hFr.1, hFr.2.1, hM⟩
  -- the point loop's body, one coordinate fewer
  · have hk2 : k ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    refine body_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _ ⟨rfl, h19, ⟨?_, by omega, ?_, ?_⟩, rfl, hFr, hM, hnx⟩
    all_goals simp only [Tactic.rf]
    · omega
    · exact hwx.sub (by omega) (by omega)
    · omega

/-- After the copy (instruction 106): the stack pointer, the slot's address `x8`, the point `x9`, `x19`, the buffer
    `x13`, the length `x18` (the capacity), `Mem`, the buffer below `NEXT`. -/
def AInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧ R .x13 = q ∧
    (R .x18).toNat = N ∧ Mem env ret top regs m M ∧ q.toNat + 16 * N ≤ (env.next M).toNat

set_option rv_sym.heap true in
/-- **After the copy**: the buffer and the slot's address saved in the frame, then the final read (no point) or the
    point loop's body from the first coordinate. -/
theorem after_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.safeT env p L.new.idx needN)
    (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hpt : SliceE env (regs .x13) (regs .x14)) {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ R M, AInv env ret top regs m q N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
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
  · exact fin_ok env p i L hp hL hnP hpanic hk hstop hstk hal hW hwS haS hoS hB _ _
      ⟨rfl, by simp only [Tactic.rf]; omega, MachineState.getMem_setMem_eq, r72, hM2⟩
  -- the point loop's body from the first coordinate
  · obtain ⟨hwp, hap⟩ := hpt.resolve_left fun h => hc (BitVec.eq_of_toNat_eq h)
    have := hwp.lt
    have hM3 := (hM2.slot (F := 160) (a := top + 18446744073709551480#64) (v := q + 8#64) slots hlim (by omega)
      (by omega))
    refine body_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB
      (outer_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hk hstop hstk hal hW hwS haS hoS hB _) _ _
      ⟨rfl, by simp only [Tactic.rf]; omega, ⟨?_, ?_, hwp, hap⟩, rfl, ⟨?_, ?_, MachineState.getMem_setMem_eq⟩,
        hM3.1, ?_⟩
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

/-- The copy loop's head (instruction 92), `t` of the `N` elements left: `AInv`'s registers, the table's cursor `x20`
    and end `x21` (`8` past the elements), the buffer's cursor `x10`, `Mem`, the buffer below `NEXT`. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧ R .x13 = q ∧
    (R .x18).toNat = N ∧ (R .x20).toNat + 16 * t = (regs .x11).toNat + 8 + 16 * N ∧
    (R .x21).toNat = (regs .x11).toNat + 8 + 16 * N ∧ (R .x10).toNat + 16 * t = q.toNat + 8 + 16 * N ∧
    1 ≤ t ∧ t ≤ N ∧ Mem env ret top regs m M ∧ q.toNat + 16 * N ≤ (env.next M).toNat

set_option rv_sym.heap true in
/-- **The copy loop**, from its head: an element read and stored in the buffer, then back to the head (one fewer)
    or past the loop. -/
theorem copy_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word} {N : Nat} (hB : Buf env m q N)
    (hwa : InWin env (regs .x11) (16 * N)) (haa : (regs .x11).toNat % 8 = 0)
    (hafter : ∀ R M, AInv env ret top regs m q N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, CInv env ret top regs m q N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CInv env ret top regs m q N) fun t R M hI ih => ?_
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
    exact ih (t - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, h18, by simp only [Tactic.rf]; omega, h21,
      by simp only [Tactic.rf]; omega, by omega, by omega, hM2, by rw [hn2]; exact hnx⟩
  -- the last element: past the loop
  · exact hafter _ _ ⟨rfl, rfl, rfl, rfl, rfl, h18, hM2, by rw [hn2]; exact hnx⟩

/-- The sizes check passed (`point.len() < 64` and `mle.len() == 1 << point.len()`): the table is not empty. -/
theorem n_ne {a b : Word}
    (h : ¬ (BinOp.ult.eval b 64#64 &&& BinOp.ult.eval (a ^^^ 1#64 <<< (b &&& 63#64).toNat) 1#64 = 0#64)) :
    a.toNat ≠ 0 := by
  simp only [BinOp.eval] at h
  by_cases h2 : (a ^^^ 1#64 <<< (b &&& 63#64).toNat).ult 1#64 = true
  · have hx : a ^^^ 1#64 <<< (b &&& 63#64).toNat = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.ult, decide_eq_true_eq] at h2; simp at h2 ⊢; omega
    have ha : a = 1#64 <<< (b &&& 63#64).toNat := by
      have := congrArg (· ^^^ 1#64 <<< (b &&& 63#64).toNat) hx
      simpa [BitVec.xor_assoc] using this
    have hk : (b &&& 63#64).toNat < 64 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hp : 2 ^ (b &&& 63#64).toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    rw [ha, BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hp]
    exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    exact (h (by simp)).elim

/-- `16 x` as the code computes it. -/
theorem shl4 {x : Word} (h : 16 * x.toNat < 2 ^ 64) : (x <<< 4).toNat = 16 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The header the function builds at `top - 128` (capacity, pointer, length), read back, `NEXT` kept. -/
theorem hdr3 {env : Env} {X : MachineState} {top a b c : Word} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) :
    (((X.setMem (top + 18446744073709551488#64) a).setMem (top + 18446744073709551496#64) b).setMem
        (top + 18446744073709551504#64) c).getMem (rvCapAt (top + 18446744073709551488#64)) = a ∧
      (((X.setMem (top + 18446744073709551488#64) a).setMem (top + 18446744073709551496#64) b).setMem
        (top + 18446744073709551504#64) c).getMem (rvPtrAt (top + 18446744073709551488#64)) = b ∧
      env.next (((X.setMem (top + 18446744073709551488#64) a).setMem (top + 18446744073709551496#64) b).setMem
        (top + 18446744073709551504#64) c) = env.next X := by
  have hlay := env.layout
  have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  have hc : rvCapAt (top + 18446744073709551488#64) = top + 18446744073709551488#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have hp : rvPtrAt (top + 18446744073709551488#64) = top + 18446744073709551496#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [hp, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]

/-- `reserve`'s `out` (the header's capacity and pointer words at `top - 128`) lies in the frame below the slots. -/
theorem grow_out {top b : Word} (hlim : 160 ≤ top.toNat)
    (h : b = rvCapAt (top + 18446744073709551488#64) ∨ b = rvPtrAt (top + 18446744073709551488#64)) :
    top.toNat - 160 ≤ b.toNat ∧ b.toNat + 104 < top.toNat := by
  have hc : rvCapAt (top + 18446744073709551488#64) = top + 18446744073709551488#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have hp : rvPtrAt (top + 18446744073709551488#64) = top + 18446744073709551496#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  rw [hc, hp] at h
  rcases h with rfl | rfl <;> omega

set_option rv_sym.heap true in
/-- **The sizes refused** (instruction 232): `Err` into the slot, the epilogue, the return. -/
theorem err_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 → R .x8 = regs .x10 → R .x12 = 8#64 → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h8 h12 hM
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x12 = 8#64 ∧
    Mem env ret top regs m M := ⟨h2, h8, h12, hM⟩
  have hl := hwS.lt
  have hM2 := (hM.out (a := regs .x10 + 8#64) (v := R .x10) (by omega) hwS hoS
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩).out
    (a := regs .x10) (v := R .x11) (by omega) hwS hoS ⟨Nat.le_refl _, by omega⟩
  rv_introT hR
  rv_symT hp with [hlim]
  exact hM2.1

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 28): the sizes checked (else `Err` into the slot and the return), the buffer
    allocated (`handle_error` on none), the header built, up to `reserve`'s call. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 160 + needA ≤ need) (hnH : 160 + needH ≤ need)
    {needR : Nat} (hnR : 160 + needR ≤ need) (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Aborts env p L.handleError.idx needH) {needN needM needP : Nat} (hnN : 160 + needN ≤ need)
    (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.safeT env p L.new.idx needN)
    (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hmle : SliceE env (regs .x11) (regs .x12)) (hpt : SliceE env (regs .x13) (regs .x14)) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → R .x12 = regs .x12 →
      R .x13 = regs .x13 → R .x14 = regs .x14 → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 h12 h13 h14 hM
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
  clear hM hmle hoS hwS
  rv_introT hR
  rv_symT hp stop [92, 232] with [hL, hlim] using [hac, hhe, hres]
  all_goals obtain ⟨hM, hmle, hoS, hwS⟩ := hpack.down
  -- the sizes refused
  · exact err_ok env p i L hp hk hstk (by omega) hal hW hwS haS hoS _ _ rfl rfl rfl hM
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
  · rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; omega
  · rw [hcap]; omega
  · rw [hcap, hptr]; right; unfold Env.Live; rw [hnx3]; omega
  · rw [hcap]; omega
  -- `reserve` found the room: the copy loop from the first element
  · have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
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
    refine copy_ok env p i L hp hstk (by omega) hal hW hBuf hwa haa
      (after_ok env p i L hp hL hnN hnM hnP hnew hmul hpanic hk hstop hstk hal hW hwS haS hoS hpt hBuf)
      (regs .x12).toNat _ _ ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by omega, le_rfl, hM3, by omega⟩
    all_goals simp only [Tactic.rf]
    · exact hptr3
    · rw [hlen3, BitVec.zero_add]
    · rw [toNat_add_ofNat (by omega)]
    · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), h16]; omega
    · rw [hlen3, hptr3, BitVec.zero_shiftLeft, BitVec.zero_add, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **`multilinear_eval::<E>` is total**: the sizes checked (else `Err`), the buffer allocated and the header built,
    `reserve`, then the copy loop. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needN needM needP needH : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need) (hnH : 160 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    (hpanic : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    specT env p i need := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [28] with [hL]
  rw [hpre_2] at hpre_8
  refine entry_ok env p i L hp hL hnA hnH hnR hres hac hhe hnN hnM hnP hnew hmul hpanic hk hstop hpre_3 hpre_12
    hpre_13 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 _ _ rfl rfl rfl rfl rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Multilinear.MultilinearEvalET

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalET.total' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalET.total
