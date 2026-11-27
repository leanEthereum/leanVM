/-
  Rv64mc.Proof.Multilinear.ShuntEvalT

  `<GenericShunt<Map<slice::Iter<Vec<E>>, _>, Result<Infallible, VerifierError>> as Iterator>::next` (index 172, the
  `multilinear_eval` collect of `verify_gkr_grand_products`) is total (`specT`): passed the result's slot (`a0`, an
  `Option<E>`) and the shunt (`a1`: the slice iterator's cursor and end, the closure's reference to the point's
  vector, the residual's address), it returns `None` at the end of the slice, else advances the cursor by one
  `Vec<E>` and calls `multilinear_eval::<E>` on that vector's elements and the point, returning `Some` of its value
  or, on `Err`, storing the error in the residual and returning `None`; or the run ends with `a0 = 2` where
  `multilinear_eval` does. It writes at most the slot, the cursor's word and the residual (`OutT`).

  The precondition (`PreT`): the slot, the shunt, the point's vector header and the residual in windows, 8-byte aligned
  and the caller's (`Owned`); the current vector header, unless the slice is exhausted, the same, and both vectors'
  elements `SliceE` (`multilinear_eval`'s `PreT`). The postcondition (`PostT`): at the end the slot holds `None`
  (`0`), otherwise the cursor moved one header (`24` bytes) on, which a caller's loop over the slice needs to end.

  ## Main definitions

  * `PreT`, `PostT`, `OutT`, `specT`, `Mem`

  ## Main results

  * `entry_ok`, `total`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalET
import Rv64mc.Gen.Tmpl.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next

namespace Rv64mc.Proof.Multilinear.ShuntEvalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next (Link tmpl)

/-- `n` bytes at `a` in a window, 8-byte aligned and the caller's at the stack pointer `sp`. -/
def Obj (env : Env) (m : MachineState) (sp a : Word) (n : Nat) : Prop :=
  InWin env a n ∧ a.toNat % 8 = 0 ∧ env.Owned m sp a n

/-- The total precondition: the slot (`24` bytes at `a0`), the shunt (`32` bytes at `a1`), the point's vector header
    (at `+ 16`) and the residual (`16` bytes, at `+ 24`) `Obj`s, the shunt's cursor word apart from the slot and the
    residual; the current vector header (the cursor at `+ 0`), unless it is the end (`+ 8`), an `Obj`; both vectors'
    elements `SliceE`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Obj env m (regs .x2) (regs .x10) 24 ∧ Obj env m (regs .x2) (regs .x11) 32 ∧
    ((regs .x11).toNat + 8 ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x11).toNat) ∧
    ((regs .x11).toNat + 8 ≤ (m.getMem (regs .x11 + 24#64)).toNat ∨
      (m.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x11).toNat) ∧
    (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) ∨
      Obj env m (regs .x2) (m.getMem (regs .x11)) 24 ∧
        SliceE env (m.getMem (m.getMem (regs .x11) + 8#64)) (m.getMem (m.getMem (regs .x11) + 16#64))) ∧
    Obj env m (regs .x2) (m.getMem (regs .x11 + 16#64)) 24 ∧
    SliceE env (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)) (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)) ∧
    Obj env m (regs .x2) (m.getMem (regs .x11 + 24#64)) 16

/-- The total postcondition: at the slice's end the slot holds `None`; otherwise the cursor moved one header on. -/
def PostT (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) → m'.getMem (regs .x10) = 0#64) ∧
    (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → m'.getMem (regs .x11) = m.getMem (regs .x11) + 24#64)

/-- What it may write of its caller's: the slot, the cursor's word, the residual. -/
def OutT (regs : Reg → Word) (m : MachineState) (a : Word) : Prop :=
  InRange (regs .x10) 24 a ∨ a = regs .x11 ∨ InRange (m.getMem (regs .x11 + 24#64)) 16 a

/-- **The total contract of the shunt's `next`**: `PreT` to `PostT`, writing at most `OutT`, or `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) PostT OutT (Stop := AbortStop)

/-- The saved slots' offsets from `top`: the return address, `s0`, `s1`. -/
abbrev offs : List Word := [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64]

/-- What the body keeps of memory: `SavedT.MemOk` writing at most `OutT`, with the three saved registers' slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (OutT regs m) offs [ret, regs .x8, regs .x9] m M

/-- The saved slots lie in the `24` bytes below `top`. -/
theorem slots : SlotsIn 24 offs := slots_le

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Mem` across a store into `OutT`**, at an address in a window, not the slots. -/
theorem Mem.out {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 24 ≤ top.toNat) (hw : InWin env a 8)
    (hslot : a.toNat + 8 ≤ top.toNat - 24 ∨ top.toNat ≤ a.toNat) (ha : OutT regs m a) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hl := hw.lt
  have hna : a ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  refine ⟨Tactic.frame_out hM.1 ha hna, by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 24) (by omega) (fun x h1 h2 => ?_) slots⟩
  · unfold InWin at hw; rcases hw with h | h <;> omega
  · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- What the last part needs besides `Mem`: the slot and the shunt the caller's, the cursor word apart from the
    slot. -/
def KeepS (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m top (regs .x10) 24 ∧ env.Owned m top (regs .x11) 32 ∧
    ((regs .x11).toNat + 8 ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x11).toNat)

/-- What the body keeps besides `Mem`: `KeepS`, the residual the caller's and apart from the cursor word (its address
    as `M` holds it). -/
def Keep (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  KeepS env top regs m ∧
    ((regs .x11).toNat + 8 ≤ (M.getMem (regs .x11 + 24#64)).toNat ∨
      (M.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x11).toNat) ∧
    env.Owned m top (M.getMem (regs .x11 + 24#64)) 16

/-- The registers above `x9` the function never writes. -/
def KeepR (regs R : Reg → Word) : Prop :=
  R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- The last store and the return (instruction 66): the stack pointer, the slot's address `x8`, the tag `x10` (`0` at
    the slice's end), the cursor moved on unless at the end, `Mem`, `Keep`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x10 ∧ KeepR regs R ∧
    (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) → R .x10 = 0#64) ∧
    (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → M.getMem (regs .x11) = m.getMem (regs .x11) + 24#64) ∧
    Mem env ret top regs m M ∧ KeepS env top regs m

set_option rv_sym.heap true in
/-- **The tag stored**, the epilogue, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 48 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) :
    ∀ R M, FInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  obtain ⟨-, -, hKR, h10, hcur, hM, ⟨hoS, hoI, hdS⟩⟩ := id hI
  have hl := hwS.lt
  have hslot : (regs .x10).toNat + 8 ≤ top.toNat - 24 ∨ top.toNat ≤ (regs .x10).toNat := by
    have := hM.1.1; have := hM.1.2.1; rcases hoS.1 with h | h <;> omega
  have hM1 := hM.out (a := regs .x10) (v := R .x10) (by omega) (hwS.sub (Nat.le_refl _) (by omega)) hslot
    (.inl ⟨Nat.le_refl _, by omega⟩)
  have hR : R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x10 ∧ KeepR regs R ∧ Mem env ret top regs m M :=
    ⟨hI.1, hI.2.1, hKR, hM⟩
  rv_introT hR
  rv_symT hp with [hlim]
  exact hM1.1

set_option rv_sym.heap true in
/-- **The slice's end**, from instruction 8 with the cursor at the end: `None`. -/
theorem end_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 48 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hwI : InWin env (regs .x11) 32)
    (haI : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (h2 : R .x2 = top + 18446744073709551568#64) (h10 : R .x10 = regs .x10) (h11 : R .x11 = regs .x11)
    (hKR : KeepR regs R) (hM : Mem env ret top regs m M) (hKp : Keep env top regs m M)
    (hce : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hce' : M.getMem (regs .x11) = M.getMem (regs .x11 + 8#64)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 := ⟨h2, h10, h11⟩
  have hpack : PLift (Mem env ret top regs m M ∧ Keep env top regs m M ∧ KeepR regs R) := ⟨⟨hM, hKp, hKR⟩⟩
  clear hM hKp
  rv_introT hR
  rv_symT hp stop [16, 66] with [hlim]
  · obtain ⟨hM, hKp, hKR⟩ := hpack.down
    exact fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun _ => rfl, fun h => absurd hce h, hM, hKp.1⟩
  · exact absurd hce' hc

set_option rv_sym.heap true in
/-- **A vector left**, from instruction 8 with the current header's words read: the cursor advanced,
    `multilinear_eval` on the vector and the point, then `Some` of its value, or the error into the residual and
    `None`; or the slice's end, if the cursor is at it after all. -/
theorem cur_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 48 + needE ≤ need)
    (heval : MultilinearEvalET.specT env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hwI : InWin env (regs .x11) 32)
    (haI : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (h2 : R .x2 = top + 18446744073709551568#64) (h10 : R .x10 = regs .x10) (h11 : R .x11 = regs .x11)
    (hKR : KeepR regs R) (hM : Mem env ret top regs m M) (hKp : Keep env top regs m M)
    (k0 : M.getMem (regs .x11) = m.getMem (regs .x11)) (k8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64))
    (k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64)) (hwC : InWin env (M.getMem (regs .x11)) 24)
    (haC : (M.getMem (regs .x11)).toNat % 8 = 0)
    (hsC : SliceE env (M.getMem (M.getMem (regs .x11) + 8#64)) (M.getMem (M.getMem (regs .x11) + 16#64)))
    (hwP : InWin env (M.getMem (regs .x11 + 16#64)) 24) (haP : (M.getMem (regs .x11 + 16#64)).toNat % 8 = 0)
    (hsP : SliceE env (M.getMem (M.getMem (regs .x11 + 16#64) + 8#64))
      (M.getMem (M.getMem (regs .x11 + 16#64) + 16#64)))
    (hwR : InWin env (M.getMem (regs .x11 + 24#64)) 16) (haR : (M.getMem (regs .x11 + 24#64)).toNat % 8 = 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hcode := hM.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  obtain ⟨wc8, ac8⟩ := hwC.dword_add (x := M.getMem (regs .x11)) (o := 0) (k := 8) hW haC (by omega) (by omega)
    (by omega)
  obtain ⟨wc16, ac16⟩ := hwC.dword_add (x := M.getMem (regs .x11)) (o := 0) (k := 16) hW haC (by omega) (by omega)
    (by omega)
  obtain ⟨wp8, ap8⟩ := hwP.dword_add (x := M.getMem (regs .x11 + 16#64)) (o := 0) (k := 8) hW haP (by omega)
    (by omega) (by omega)
  obtain ⟨wp16, ap16⟩ := hwP.dword_add (x := M.getMem (regs .x11 + 16#64)) (o := 0) (k := 16) hW haP (by omega)
    (by omega) (by omega)
  have hR : R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 := ⟨h2, h10, h11⟩
  have hpack : PLift (Mem env ret top regs m M ∧ Keep env top regs m M ∧ KeepR regs R ∧
      SliceE env (M.getMem (M.getMem (regs .x11) + 8#64)) (M.getMem (M.getMem (regs .x11) + 16#64)) ∧
      SliceE env (M.getMem (M.getMem (regs .x11 + 16#64) + 8#64)) (M.getMem (M.getMem (regs .x11 + 16#64) + 16#64)) ∧
      InWin env (M.getMem (regs .x11)) 24 ∧ InWin env (M.getMem (regs .x11 + 16#64)) 24) :=
    ⟨⟨hM, hKp, hKR, hsC, hsP, hwC, hwP⟩⟩
  clear hM hKp hKR hsC hsP hwC hwP
  rv_introT hR
  rv_symT hp stop [66] with [hL, hlim] using [heval]
  all_goals obtain ⟨hM, ⟨⟨hoS, hoI, hdS⟩, hdR, hoR⟩, hKR, hsC, hsP, hwC, hwP⟩ := hpack.down
  -- the slice's end after all
  · exact fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun _ => rfl, fun h => absurd (by rw [← k0, ← k8]; exact hc) h, hM, hoS, hoI, hdS⟩
  -- the current vector's and the point's words, and `multilinear_eval`'s precondition
  · exact wc8
  · exact wc16
  · exact wp8
  · exact wp16
  · exact hsC
  · exact hsP
  -- `multilinear_eval` returned: `Some`, or the error into the residual
  all_goals
    have hlay := env.layout
    have hlI := hwI.lt
    have hlR := hwR.lt
    have hlS := hwS.lt
    have hnx1 := hret1_14.2.1
    have hnxM' := hM.1.2.1
    have hslotI : (regs .x11).toNat + 8 ≤ top.toNat - 24 ∨ top.toNat ≤ (regs .x11).toNat := by
      rcases hoI.1 with h | h <;> omega
    have hM' := hM.out (a := regs .x11) (v := M.getMem (regs .x11) + 24#64) (by omega)
      (hwI.sub (Nat.le_refl _) (by omega)) hslotI (.inr (.inl rfl))
    have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by tn
    obtain ⟨hM1, -⟩ := hM'.call_at (K := 24) (F := 48) slots (by omega) hlim (by tn) hret1_14
      (fun a ha => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e48] at ha
        omega)
      keep1_1 hret1_16 hret1_15
    have hx11 : m1.getMem (regs .x11) = m.getMem (regs .x11) + 24#64 := by
      have hnx' := hM'.1.1
      have hnx'' := hret1_14.1
      rw [hret1_14.2.2 _ (fun hw => by
        unfold Env.MayWrite at hw
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e48] at hw
        have := hwI.ne_next (x := regs .x11) (Nat.le_refl _) (by omega)
        rcases hoI.1 with h | h <;> rcases hw with hw | hw | hw | hw <;>
          first | omega | (have := congrArg BitVec.toNat hw; omega)),
        MachineState.getMem_setMem_eq, k0]
  · have hM2 := Mem.out hM1 (a := regs .x10 + 8#64) (v := m1.getMem (top + 18446744073709551576#64)) (by omega)
      (hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
      (by rw [toNat_add_ofNat (by omega)]; rcases hoS.1 with h | h <;> omega)
      (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
    have hM3 := Mem.out hM2 (a := regs .x10 + 16#64) (v := m1.getMem (top + 18446744073709551584#64)) (by omega)
      (hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]))
      (by rw [toNat_add_ofNat (by omega)]; rcases hoS.1 with h | h <;> omega)
      (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
    refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1, fun _ => ?_, hM3, hoS, hoI, hdS⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)), hx11]
  · have hslotR : ∀ o : Nat, o ≤ 8 → (M.getMem (regs .x11 + 24#64) + BitVec.ofNat 64 o).toNat + 8 ≤ top.toNat - 24 ∨
        top.toNat ≤ (M.getMem (regs .x11 + 24#64) + BitVec.ofNat 64 o).toNat := fun o ho => by
      rw [toNat_add_ofNat (by omega)]; rcases hoR.1 with h | h <;> omega
    have hM2 := Mem.out hM1 (a := M.getMem (regs .x11 + 24#64)) (v := m1.getMem (top + 18446744073709551576#64))
      (by omega) (hwR.sub (Nat.le_refl _) (by omega)) (by simpa using hslotR 0 (by omega))
      (.inr (.inr (by rw [← k24]; exact ⟨Nat.le_refl _, by omega⟩)))
    have hM3 := Mem.out hM2 (a := M.getMem (regs .x11 + 24#64) + 8#64) (v := m1.getMem (top + 18446744073709551584#64))
      (by omega) (hwR.sub (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]))
      (hslotR 8 (by omega))
      (.inr (.inr (by rw [← k24]; exact ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; omega⟩)))
    refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1, fun _ => ?_, hM3, hoS, hoI, hdS⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hx11]

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 8): the end of the slice (`None`), or the cursor advanced, `multilinear_eval`
    on the current vector and the point, then `Some` of its value or the error into the residual and `None`. The
    precondition's words are given as the prologue's memory `M` holds them (`hK`: it agrees with the entry's off the
    three slots). -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 48 + needE ≤ need)
    (heval : MultilinearEvalET.specT env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : Obj env m top (regs .x10) 24) (hI : Obj env m top (regs .x11) 32)
    (hdS : (regs .x11).toNat + 8 ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x11).toNat)
    (hdR : (regs .x11).toNat + 8 ≤ (m.getMem (regs .x11 + 24#64)).toNat ∨
      (m.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x11).toNat)
    (hcur : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) ∨
      Obj env m top (m.getMem (regs .x11)) 24 ∧
        SliceE env (m.getMem (m.getMem (regs .x11) + 8#64)) (m.getMem (m.getMem (regs .x11) + 16#64)))
    (hP : Obj env m top (m.getMem (regs .x11 + 16#64)) 24)
    (hsP : SliceE env (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64))
      (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)))
    (hRs : Obj env m top (m.getMem (regs .x11 + 24#64)) 16) :
    ∀ R M, R .x2 = top + 18446744073709551568#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → KeepR regs R →
      Mem env ret top regs m M →
      (∀ a : Word, a.toNat + 8 ≤ top.toNat - 24 ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 hKR hM hK
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  obtain ⟨hwS, haS, hoS⟩ := hS
  obtain ⟨hwI, haI, hoI⟩ := hI
  have hlI := hwI.lt
  have ko : ∀ {a : Word} {n : Nat}, env.Owned m top a n → 8 ≤ n → ∀ o : Nat, o + 8 ≤ n →
      M.getMem (a + BitVec.ofNat 64 o) = m.getMem (a + BitVec.ofNat 64 o) := fun {a n} h hn o ho =>
    hK _ (by rw [toNat_add_ofNat (by have := h.2; omega)]; rcases h.1 with h | h <;> omega)
  have k0 : M.getMem (regs .x11) = m.getMem (regs .x11) := by simpa using ko hoI (by omega) 0 (by omega)
  have k8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) := ko hoI (by omega) 8 (by omega)
  have k16 : M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) := ko hoI (by omega) 16 (by omega)
  have k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64) := ko hoI (by omega) 24 (by omega)
  obtain ⟨hwP, haP, hoP⟩ := hP
  have kp8 := ko hoP (by omega) 8 (by omega)
  have kp16 := ko hoP (by omega) 16 (by omega)
  obtain ⟨hwRs, haRs, hoRs⟩ := hRs
  rw [← k16] at hwP haP hoP kp8 kp16
  rw [← k16, ← kp8, ← kp16] at hsP
  rw [← k24] at hwRs haRs hoRs hdR
  have hKp : Keep env top regs m M := ⟨⟨hoS, hoI, hdS⟩, hdR, hoRs⟩
  rcases hcur with hce | ⟨⟨hwC, haC, hoC⟩, hsC⟩
  · exact end_ok env p i L hp hk hstk (by omega) hal hW hwS haS hwI haI h2 h10 h11 hKR hM hKp hce
      (by rw [k0, k8]; exact hce)
  · have kc8 := ko hoC (by omega) 8 (by omega)
    have kc16 := ko hoC (by omega) 16 (by omega)
    rw [← k0] at hwC haC hoC kc8 kc16
    rw [← k0, ← kc8, ← kc16] at hsC
    exact cur_ok env p i L hp hL hnE heval hk hstop hstk hal hW hwS haS hwI haI h2 h10 h11 hKR hM hKp k0 k8 k24
      hwC haC hsC hwP haP hsP hwRs haRs

set_option rv_sym.heap true in
/-- **The shunt's `next` is total**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 48 + needE ≤ need) (heval : MultilinearEvalET.specT env p L.multilinearEvalE.idx needE) :
    specT env p i need := by
  rv_autoT hp stop [8] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_16 hpre_19 hpre_24
  refine entry_ok env p i L hp hL hnE heval hk hstop hpre_3 hpre_26 hpre_27 ⟨hpre_6, hpre_7, hpre_8, hpre_9⟩
    ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18, hpre_19, hpre_20⟩ hpre_21
    ⟨hpre_22, hpre_23, hpre_24, hpre_25⟩ _ _ rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by tn
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by tn
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by tn
    intro a ha
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

end Rv64mc.Proof.Multilinear.ShuntEvalT

/-- info: 'Rv64mc.Proof.Multilinear.ShuntEvalT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ShuntEvalT.total
