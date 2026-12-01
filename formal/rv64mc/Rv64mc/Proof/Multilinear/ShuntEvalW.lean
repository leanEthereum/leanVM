/-
  Rv64mc.Proof.Multilinear.ShuntEvalW

  `<GenericShunt<Map<slice::Iter<Vec<E>>, _>, Result<Infallible, VerifierError>> as Iterator>::next` (index 172)
  computes one step of `Model.multilinearEvalRust` (`total : FnT`, statement in `ShuntEvalW/Defs.lean`): at the
  slice's end `None` with the residual kept; otherwise the cursor advanced, `multilinear_eval::<E>` (90) called on
  the current vector's elements `c` and the point's `pt` through its functional total contract
  (`MultilinearEvalEW.FnT`), and `Some` of its value with the residual kept, or `None` with the error's first word
  (not `Ok`'s niche) in the residual; or the run ends with `a0 = 2` where `multilinear_eval` does.

  `ShuntEvalT`'s proof, with values: the vectors' `ESl`s are carried from the entry's memory across the prologue's
  stores to the frame (`esl_keep`) and the cursor's store (`esl_store`, the shunt at or above the stack pointer);
  after the call the slot's tag, read against `MultilinearEvalE.Post`, decides the branch, and the residual is apart
  from the slot.

  ## Main results

  * `esl_keep`, `esl_store`, `fin_ok`, `end_ok`, `cur_ok`, `entry_ok`, `total`
-/

import Rv64mc.Proof.Multilinear.ShuntEvalW.Defs
import Rv64mc.Proof.Multilinear.MultilinearEvalEW

namespace Rv64mc.Proof.Multilinear.ShuntEvalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.ShuntEvalT (PreT PostT OutT Obj Mem Keep KeepS KeepR FInv)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Multilinear.ShuntEvalT (slots Mem.out)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `ESl` across a memory that keeps its header's two words and the words below `NEXT`, `NEXT` not lowered. -/
theorem esl_keep {env : Env} {m M : MachineState} {h : Word} {xs : List E} (hE : ESl env m h xs)
    (h8 : M.getMem (h + 8#64) = m.getMem (h + 8#64)) (h16 : M.getMem (h + 16#64) = m.getMem (h + 16#64))
    (hnx : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b) : ESl env M h xs := by
  obtain ⟨⟨hlen, hel⟩, hlive⟩ := hE
  unfold ESl
  rw [h8, h16]
  unfold Env.Live at hlive ⊢
  simp only [Layouts.E.byteSize] at hlive ⊢
  refine ⟨⟨hlen, hel.keep fun b hb => hk b ?_⟩, by omega⟩
  unfold InRange at hb
  simp only [List.length_map, Layouts.E.byteSize] at hb
  omega

/-- `ESl`'s elements across a store at or above the stack's limit, as `multilinear_eval`'s precondition reads them. -/
theorem esl_store {env : Env} {M : MachineState} {h a v : Word} {xs : List E} (hE : ESl env M h xs)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (ha : env.stackLimit.toNat ≤ a.toNat) :
    EListAt (M.setMem a v) (M.getMem (h + 8#64)) (xs.map Model.limbs) ∧
      env.Live (M.setMem a v) (M.getMem (h + 8#64)) (Layouts.E.byteSize * xs.length) := by
  have hlay := env.layout
  obtain ⟨⟨-, hel⟩, hlive⟩ := hE
  have hne : env.next (M.setMem a v) = env.next M := by
    unfold Env.next; exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  unfold Env.Live at hlive ⊢
  simp only [Layouts.E.byteSize] at hlive ⊢
  refine ⟨hel.keep fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_), by rw [hne]; exact hlive⟩
  unfold InRange at hb
  simp only [List.length_map, Layouts.E.byteSize] at hb
  omega

set_option rv_sym.heap true in
/-- **The tag stored**, the epilogue, the return, given the step's values in the final memory. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {c pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF c pt) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 48 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) :
    ∀ R M, FInv env ret top regs m R M →
      (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → Step c pt regs m (M.setMem (regs .x10) (R .x10))) →
      (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) →
        (M.setMem (regs .x10) (R .x10)).getMem (m.getMem (regs .x11 + 24#64)) =
          m.getMem (m.getMem (regs .x11 + 24#64))) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hS hE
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
/-- **The slice's end**, from instruction 8 with the cursor at the end: `None`, the residual kept. -/
theorem end_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {c pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF c pt) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 48 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hwI : InWin env (regs .x11) 32)
    (haI : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (h2 : R .x2 = top + 18446744073709551568#64) (h10 : R .x10 = regs .x10) (h11 : R .x11 = regs .x11)
    (hKR : KeepR regs R) (hM : Mem env ret top regs m M) (hKp : Keep env top regs m M)
    (hce : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hce' : M.getMem (regs .x11) = M.getMem (regs .x11 + 8#64))
    (k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64))
    (hres : M.getMem (M.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)))
    (hdSR : (regs .x10).toNat + 24 ≤ (M.getMem (regs .x11 + 24#64)).toNat ∨
      (M.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 := ⟨h2, h10, h11⟩
  have hpack : PLift (Mem env ret top regs m M ∧ Keep env top regs m M ∧ KeepR regs R ∧
      ((regs .x10).toNat + 24 ≤ (M.getMem (regs .x11 + 24#64)).toNat ∨
        (M.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat)) := ⟨⟨hM, hKp, hKR, hdSR⟩⟩
  clear hM hKp hdSR
  rv_introT hR
  rv_symT hp stop [16, 66] with [hlim]
  · obtain ⟨hM, hKp, hKR, hdSR⟩ := hpack.down
    refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun _ => rfl, fun h => absurd hce h, hM, hKp.1⟩ (fun h => absurd hce h) (fun _ => ?_)
    rw [← k24, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hres, k24]
  · exact absurd hce' hc

set_option rv_sym.heap true in
/-- **A vector left**, from instruction 8 with the current header's words read: the cursor advanced,
    `multilinear_eval` on the vector and the point, then `Some` of its value, or the error into the residual and
    `None`, as `Model.multilinearEvalRust` says; or the slice's end, if the cursor is at it after all. -/
theorem cur_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 48 + needE ≤ need)
    (heval : MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF c pt) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hwI : InWin env (regs .x11) 32)
    (haI : (regs .x11).toNat % 8 = 0) (hx2 : top.toNat ≤ (regs .x11).toNat) {R : Reg → Word} {M : MachineState}
    (h2 : R .x2 = top + 18446744073709551568#64) (h10 : R .x10 = regs .x10) (h11 : R .x11 = regs .x11)
    (hKR : KeepR regs R) (hM : Mem env ret top regs m M) (hKp : Keep env top regs m M)
    (k0 : M.getMem (regs .x11) = m.getMem (regs .x11)) (k8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64))
    (k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64)) (hwC : InWin env (M.getMem (regs .x11)) 24)
    (haC : (M.getMem (regs .x11)).toNat % 8 = 0)
    (hsC : SliceE env (M.getMem (M.getMem (regs .x11) + 8#64)) (M.getMem (M.getMem (regs .x11) + 16#64)))
    (hwP : InWin env (M.getMem (regs .x11 + 16#64)) 24) (haP : (M.getMem (regs .x11 + 16#64)).toNat % 8 = 0)
    (hsP : SliceE env (M.getMem (M.getMem (regs .x11 + 16#64) + 8#64))
      (M.getMem (M.getMem (regs .x11 + 16#64) + 16#64)))
    (hwR : InWin env (M.getMem (regs .x11 + 24#64)) 16) (haR : (M.getMem (regs .x11 + 24#64)).toNat % 8 = 0)
    (hcE : ESl env M (M.getMem (regs .x11)) c) (hpE : ESl env M (M.getMem (regs .x11 + 16#64)) pt)
    (hres : M.getMem (M.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)))
    (hdSR : (regs .x10).toNat + 24 ≤ (M.getMem (regs .x11 + 24#64)).toNat ∨
      (M.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat) :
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
      InWin env (M.getMem (regs .x11)) 24 ∧ InWin env (M.getMem (regs .x11 + 16#64)) 24 ∧
      ESl env M (M.getMem (regs .x11)) c ∧ ESl env M (M.getMem (regs .x11 + 16#64)) pt ∧
      ((regs .x10).toNat + 24 ≤ (M.getMem (regs .x11 + 24#64)).toNat ∨
        (M.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat)) :=
    ⟨⟨hM, hKp, hKR, hsC, hsP, hwC, hwP, hcE, hpE, hdSR⟩⟩
  clear hM hKp hKR hsC hsP hwC hwP hcE hpE hdSR
  rv_introT hR
  rv_symT hp stop [66] with [hL, hlim] using [heval c pt]
  all_goals obtain ⟨hM, ⟨⟨hoS, hoI, hdS⟩, hdR, hoR⟩, hKR, hsC, hsP, hwC, hwP, hcE, hpE, hdSR⟩ := hpack.down
  -- the slice's end after all
  · refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun _ => rfl, fun h => absurd (by rw [← k0, ← k8]; exact hc) h, hM, hoS, hoI, hdS⟩
      (fun h => absurd (by rw [← k0, ← k8]; exact hc) h) (fun _ => ?_)
    have hl := hwS.lt
    rw [← k24, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hres, k24]
  -- the current vector's and the point's words, and `multilinear_eval`'s precondition
  · exact wc8
  · exact wc16
  · exact wp8
  · exact wp16
  · exact hsC
  · exact hsP
  · exact hcE.1.1
  · exact (esl_store hcE hnxM (by omega)).1
  · exact (esl_store hcE hnxM (by omega)).2
  · exact hpE.1.1
  · exact (esl_store hpE hnxM (by omega)).1
  · exact (esl_store hpE hnxM (by omega)).2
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
      keep1_1 hret1_17 hret1_15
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
    have hr1 : m1.getMem (M.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)) := by
      have hnx' := hM'.1.1
      have hnx'' := hret1_14.1
      rw [hret1_14.2.2 _ (fun hw => by
        unfold Env.MayWrite at hw
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e48] at hw
        have := hwR.ne_next (x := M.getMem (regs .x11 + 24#64)) (Nat.le_refl _) (by omega)
        rcases hoR.1 with h | h <;> rcases hw with hw | hw | hw | hw <;>
          first | omega | (have := congrArg BitVec.toNat hw; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hdR with h | h <;> omega)), hres]
    have ea8 : top + 18446744073709551568#64 + BitVec.ofNat 64 8 = top + 18446744073709551576#64 := by
      rw [BitVec.add_assoc]; rfl
    have ea16 : top + 18446744073709551576#64 + BitVec.ofNat 64 8 = top + 18446744073709551584#64 := by
      rw [BitVec.add_assoc]; rfl
    have ea0 : ∀ a : Word, a + BitVec.ofNat 64 0 = a := fun a => BitVec.add_zero a
  · rcases hv : Model.multilinearEvalRust c pt with _ | v
    · rw [hv] at hret1_16
      exact absurd (by simpa [ea0] using hret1_16.1) hc
    rw [hv] at hret1_16
    obtain ⟨-, hv0, hv1⟩ := hret1_16
    simp only [Layouts.ResultE.Ok.f0, Layouts.E.c0, Layouts.E.c1, ea0, ea8, ea16] at hv0 hv1
    have hM2 := Mem.out hM1 (a := regs .x10 + 8#64) (v := m1.getMem (top + 18446744073709551576#64)) (by omega)
      (hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
      (by rw [toNat_add_ofNat (by omega)]; rcases hoS.1 with h | h <;> omega)
      (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
    have hM3 := Mem.out hM2 (a := regs .x10 + 16#64) (v := m1.getMem (top + 18446744073709551584#64)) (by omega)
      (hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]))
      (by rw [toNat_add_ofNat (by omega)]; rcases hoS.1 with h | h <;> omega)
      (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
    have n8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have n16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1, fun _ => ?_, hM3, hoS, hoI, hdS⟩
      (fun _ => ?_) (fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1)
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hx11]
    · rw [Tactic.rf_get_x10]
      simp only [Step, hv, OptionEAt, EAt]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, ea0, MachineState.getMem_setMem_eq]
      · simp only [Layouts.OptionE.Some.f0, Layouts.E.c0, ea0]
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hv0]
      · simp only [Layouts.OptionE.Some.f0, Layouts.E.c1]
        have e : regs .x10 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = regs .x10 + 16#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [e, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hv1]
      · rw [← k24, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [n16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [n8]; omega)), hr1, k24]
  · rcases hv : Model.multilinearEvalRust c pt with _ | v
    swap
    · rw [hv] at hret1_16
      have h := hret1_16.1
      simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, ea0] at h
      rw [h] at hc
      exact absurd hc (by decide)
    rw [hv] at hret1_16
    obtain ⟨-, hne⟩ := hret1_16
    simp only [Layouts.ResultE.Err.f0, ea8] at hne
    have hslotR : ∀ o : Nat, o ≤ 8 → (M.getMem (regs .x11 + 24#64) + BitVec.ofNat 64 o).toNat + 8 ≤ top.toNat - 24 ∨
        top.toNat ≤ (M.getMem (regs .x11 + 24#64) + BitVec.ofNat 64 o).toNat := fun o ho => by
      rw [toNat_add_ofNat (by omega)]; rcases hoR.1 with h | h <;> omega
    have hM2 := Mem.out hM1 (a := M.getMem (regs .x11 + 24#64)) (v := m1.getMem (top + 18446744073709551576#64))
      (by omega) (hwR.sub (Nat.le_refl _) (by omega)) (by simpa using hslotR 0 (by omega))
      (.inr (.inr (by rw [← k24]; exact ⟨Nat.le_refl _, by omega⟩)))
    have hM3 := Mem.out hM2 (a := M.getMem (regs .x11 + 24#64) + 8#64)
      (v := m1.getMem (top + 18446744073709551584#64))
      (by omega) (hwR.sub (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]))
      (hslotR 8 (by omega))
      (.inr (.inr (by rw [← k24]; exact ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; omega⟩)))
    have r8 : (M.getMem (regs .x11 + 24#64) + 8#64).toNat = (M.getMem (regs .x11 + 24#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    refine fin_ok env p i L hp hk hstk (by omega) hal hW hwS haS _ _
      ⟨rfl, rfl, hKR, fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1, fun _ => ?_, hM3, hoS, hoI, hdS⟩
      (fun _ => ?_) (fun h => absurd (by rw [← k0, ← k8] at h; exact h) hc_1)
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [r8]; rcases hdR with h | h <;> omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hx11]
    · rw [Tactic.rf_get_x10]
      simp only [Step, hv, OptionEAt]
      refine ⟨?_, ?_⟩
      · simp only [Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, ea0, MachineState.getMem_setMem_eq]
      · rw [← k24, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [r8]; omega)), MachineState.getMem_setMem_eq]
        exact hne

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 8): the end of the slice (`None`), or the cursor advanced, `multilinear_eval`
    on the current vector and the point, then the step of `Model.multilinearEvalRust`. The precondition's words are
    given as the prologue's memory `M` holds them (`hK`: it agrees with the entry's off the three slots). -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 48 + needE ≤ need)
    (heval : MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF c pt) OutT ret top regs m r' m' →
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
    (hRs : Obj env m top (m.getMem (regs .x11 + 24#64)) 16)
    (hcE : m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → ESl env m (m.getMem (regs .x11)) c)
    (hpE : ESl env m (m.getMem (regs .x11 + 16#64)) pt)
    (hdSR : (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 24#64)).toNat ∨
      (m.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat)
    (hx2 : top.toNat ≤ (regs .x11).toNat) :
    ∀ R M, R .x2 = top + 18446744073709551568#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → KeepR regs R →
      Mem env ret top regs m M →
      (∀ a : Word, a.toNat + 8 ≤ top.toNat - 24 ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 hKR hM hK
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hnxm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have kb : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb => hK b (.inl (by omega))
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
  have hpE' := esl_keep hpE kp8 kp16 hnxm kb
  obtain ⟨hwRs, haRs, hoRs⟩ := hRs
  have hres : M.getMem (M.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)) := by
    rw [k24]; simpa using ko hoRs (by omega) 0 (by omega)
  rw [← k16] at hwP haP hoP kp8 kp16 hpE'
  rw [← k16, ← kp8, ← kp16] at hsP
  rw [← k24] at hwRs haRs hoRs hdR hdSR
  have hKp : Keep env top regs m M := ⟨⟨hoS, hoI, hdS⟩, hdR, hoRs⟩
  rcases hcur with hce | ⟨⟨hwC, haC, hoC⟩, hsC⟩
  · exact end_ok env p i L hp hk hstk (by omega) hal hW hwS haS hwI haI h2 h10 h11 hKR hM hKp hce
      (by rw [k0, k8]; exact hce) k24 hres hdSR
  · have kc8 := ko hoC (by omega) 8 (by omega)
    have kc16 := ko hoC (by omega) 16 (by omega)
    by_cases hce : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64)
    · exact end_ok env p i L hp hk hstk (by omega) hal hW hwS haS hwI haI h2 h10 h11 hKR hM hKp hce
        (by rw [k0, k8]; exact hce) k24 hres hdSR
    have hcE' := esl_keep (hcE hce) kc8 kc16 hnxm kb
    rw [← k0] at hwC haC hoC kc8 kc16 hcE'
    rw [← k0, ← kc8, ← kc16] at hsC
    exact cur_ok env p i L hp hL hnE heval hk hstop hstk hal hW hwS haS hwI haI hx2 h2 h10 h11 hKR hM hKp k0 k8 k24
      hwC haC hsC hwP haP hsP hwRs haRs hcE' hpE' hres hdSR

set_option rv_sym.heap true in
/-- **The shunt's `next` computes one step of `Model.multilinearEvalRust`**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 48 + needE ≤ need) (heval : MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needE) :
    FnT env p i need := by
  intro c pt
  rv_autoT hp stop [8] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_16 hpre_19 hpre_24 hpre_31
  refine entry_ok env p i L hp hL hnE heval hk hstop hpre_3 hpre_32 hpre_33 ⟨hpre_6, hpre_7, hpre_8, hpre_9⟩
    ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18, hpre_19, hpre_20⟩ hpre_21
    ⟨hpre_22, hpre_23, hpre_24, hpre_25⟩ hpre_26 ⟨⟨hpre_27, hpre_28⟩, hpre_29⟩ hpre_30 hpre_31 _ _ rfl rfl
    rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by tn
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by tn
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by tn
    intro a ha
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

end Rv64mc.Proof.Multilinear.ShuntEvalW

/-- info: 'Rv64mc.Proof.Multilinear.ShuntEvalW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ShuntEvalW.total
