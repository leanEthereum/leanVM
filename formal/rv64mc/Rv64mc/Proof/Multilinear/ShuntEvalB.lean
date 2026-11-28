/-
  Rv64mc.Proof.Multilinear.ShuntEvalB

  `<GenericShunt<Map<slice::Iter<Vec<E>>, _>, Result<Infallible, VerifierError>> as Iterator>::next` (172, the
  `multilinear_eval` collect of `verify_gkr_grand_products`) never aborts on a heap holding its budget (`specB`):
  `ShuntEvalT`'s total contract with no stopping set, under `PreB`, `ShuntEvalT.PreT` and `Fits env shBudget`, and
  the two vectors' elements `Placed` (for `HoldsT.within`). Its only abort is `multilinear_eval::<E>`'s, which it calls
  on the current vector and the point unless the slice is exhausted; that is taken with its contract with no abort
  (`MultilinearEvalEB.specB`), whose budget `shBudget` is (`mleBudget` at the current vector's and the point's
  lengths, `0` at the slice's end). The proof is `ShuntEvalT`'s; `NEXT` at the call is the entry's (the prologue
  writes only its three slots).

  ## Main definitions

  * `shBudget`, `PreB`, `specB`

  ## Main results

  * `cur_ok`, `entry_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.ShuntEvalT
import Rv64mc.Proof.Multilinear.MultilinearEvalEB

namespace Rv64mc.Proof.Multilinear.ShuntEvalB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Multilinear.MultilinearEvalEB (mleBudget)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)
open Rv64mc.Proof.Multilinear.ShuntEvalT (Obj PreT PostT OutT Mem slots Keep KeepS KeepR FInv fin_ok end_ok)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next (Link tmpl)

/-- `multilinear_eval`'s budget at the current vector's and the point's lengths; none at the slice's end. -/
def shBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  if m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) then 0 else
    64 * (m.getMem (m.getMem (regs .x11) + 16#64)).toNat + 160 +
      scaledBudget * (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat

/-- The precondition with no abort: `ShuntEvalT.PreT`, `Fits` of `shBudget`, the point's elements and (unless the
    slice is exhausted) the current vector's `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env shBudget regs m ∧
    ((m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64))
        (16 * (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat)) ∧
    (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) ∨
      (m.getMem (m.getMem (regs .x11) + 16#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x11) + 8#64)) (16 * (m.getMem (m.getMem (regs .x11) + 16#64)).toNat))

/-- **The shunt's `next` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) PostT OutT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **A vector left**, from instruction 8 with the current header's words read: the cursor advanced,
    `multilinear_eval` on the vector and the point, then `Some` of its value, or the error into the residual and
    `None`; or the slice's end, if the cursor is at it after all. -/
theorem cur_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 48 + needE ≤ need)
    (heval : MultilinearEvalEB.specB env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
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
    (hwR : InWin env (M.getMem (regs .x11 + 24#64)) 16) (haR : (M.getMem (regs .x11 + 24#64)).toNat % 8 = 0)
    (hfit : M.getMem (regs .x11) ≠ M.getMem (regs .x11 + 8#64) →
      (env.next M).toNat + (64 * (M.getMem (M.getMem (regs .x11) + 16#64)).toNat + 160 +
        scaledBudget * (M.getMem (M.getMem (regs .x11 + 16#64) + 16#64)).toNat) ≤ env.heapEnd.toNat) :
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
      (M.getMem (regs .x11) ≠ M.getMem (regs .x11 + 8#64) →
        (env.next M).toNat + (64 * (M.getMem (M.getMem (regs .x11) + 16#64)).toNat + 160 +
          scaledBudget * (M.getMem (M.getMem (regs .x11 + 16#64) + 16#64)).toNat) ≤ env.heapEnd.toNat)) :=
    ⟨⟨hM, hKp, hKR, hsC, hsP, hwC, hwP, hfit⟩⟩
  clear hM hKp hKR hsC hsP hwC hwP hfit
  rv_introT hR
  rv_symT hp stop [66] with [hL, hlim] using [heval]
  all_goals obtain ⟨hM, ⟨⟨hoS, hoI, hdS⟩, hdR, hoR⟩, hKR, hsC, hsP, hwC, hwP, hfit⟩ := hpack.down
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
  · simp only [mleBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact hfit hc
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
    (heval : MultilinearEvalEB.specB env p L.multilinearEvalE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env PostT OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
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
    (hRs : Obj env m top (m.getMem (regs .x11 + 24#64)) 16) (hfitm : Fits env shBudget regs m) :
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
    have hnM : env.next M = env.next m := by
      unfold Env.next; exact hK _ (by have := hlay.2.2.2; omega)
    refine cur_ok env p i L hp hL hnE heval hk hstk hal hW hwS haS hwI haI h2 h10 h11 hKR hM hKp k0 k8 k24
      hwC haC hsC hwP haP hsP hwRs haRs fun hne => ?_
    unfold Fits shBudget at hfitm
    have hne' : ¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) := by rw [← k0, ← k8]; exact hne
    simp only [hne', ↓reduceIte] at hfitm
    rw [hnM, kc16, kp16, k0, k16]
    exact hfitm

set_option rv_sym.heap true in
/-- **The shunt's `next` never aborts** under `Fits` of `shBudget`: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 48 + needE ≤ need) (heval : MultilinearEvalEB.specB env p L.multilinearEvalE.idx needE) :
    specB env p i need := by
  rv_autoT hp stop [8] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_16 hpre_19 hpre_24
  refine entry_ok env p i L hp hL hnE heval hk hpre_3 hpre_29 hpre_30 ⟨hpre_6, hpre_7, hpre_8, hpre_9⟩
    ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18, hpre_19, hpre_20⟩ hpre_21
    ⟨hpre_22, hpre_23, hpre_24, hpre_25⟩ hpre_26 _ _ rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by tn
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by tn
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by tn
    intro a ha
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]


/-- `PreB` at the heap end `NEXT + shBudget`: the slot, the shunt, the headers and the residual the caller's
    (`Owned`), both vectors' elements `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + shBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨w1, a1, o1⟩, ⟨w2, a2, o2⟩, d1, d2, hc, ⟨w3, a3, o3⟩, s3, ⟨w4, a4, o4⟩⟩, hf, pP, pC⟩,
    -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hle : (env.next m).toNat ≤ hE.toNat := by omega
  have sl : ∀ {q l : Word}, SliceE env q l → (l.toNat = 0 ∨ Placed env m q (16 * l.toNat)) →
      SliceE (env.lowerHeap hE) q l := fun hs hp => by
    rcases hs with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hp with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hle, ha⟩
  refine ⟨⟨⟨OwnSliceB.inWin_lower w1 o1 hlim hn hle, a1, o1⟩, ⟨OwnSliceB.inWin_lower w2 o2 hlim hn hle, a2, o2⟩,
    d1, d2, ?_, ⟨OwnSliceB.inWin_lower w3 o3 hlim hn hle, a3, o3⟩, sl s3 pP,
    ⟨OwnSliceB.inWin_lower w4 o4 hlim hn hle, a4, o4⟩⟩, ?_, pP, pC⟩
  · rcases hc with h0 | ⟨⟨wc, ac, oc⟩, sc⟩
    · exact .inl h0
    rcases pC with h0 | pC
    · exact .inl h0
    · exact .inr ⟨⟨OwnSliceB.inWin_lower wc oc hlim hn hle, ac, oc⟩, sl sc pC⟩
  · show (env.next m).toNat + shBudget regs m ≤ _
    rw [Env.lowerHeap_heapEnd (by omega)]
    omega

end Rv64mc.Proof.Multilinear.ShuntEvalB

/-- info: 'Rv64mc.Proof.Multilinear.ShuntEvalB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ShuntEvalB.total
