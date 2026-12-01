/-
  Rv64mc.Proof.Whir.ReadOodPE

  `read_ood` (function 47) against its partial contract with the error's payload (`specE`): `readOodSpec`'s
  postcondition, and on `Err` the error's first word (`slot + 8`) not `Result<(), VerifierError>`'s `Ok` niche
  (`usize::MAX`), so that a caller passing the error on returns an `Err`. Its two errors: `grind_check`'s, in `x10`
  where the branch found it not the niche (`err_okE`), and `next_scalar`'s, the word its `ResultEAt none` keeps from
  the niche (`tail_okE`); on `Ok` the slot's first word is the point's capacity. The proof is `ReadOodP.ok`'s, its
  parts reused, the exits re-proved.

  ## Main definitions

  * `PostE`, `specE`, `EInvE`

  ## Main results

  * `err_okE`, `tail_okE`, `okE`
-/

import Rv64mc.Proof.Whir.ReadOodP
import Rv64mc.Spec.Runtime.ErrPay

namespace Rv64mc.Proof.Whir.ReadOodPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript Rv64mc.Proof.Whir.ReadOodP
open Rv64mc.Gen.Verifier.ReadOod (Link tmpl)

/-- `OodPost`, and on `Err` the error's first word not `Result<(), VerifierError>`'s `Ok` niche. -/
def PostE (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  OodPost env t regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- **`read_ood`'s partial contract with the error's payload.** -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (TPre env Layouts.ResultVecEE.byteSize t) (PostE env t) (TOut Layouts.ResultVecEE.byteSize)

/-- `EInv`, and `grind_check`'s error in `x10` not the niche. -/
def EInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  EInv env ret top regs m R M ∧ R .x10 ≠ 18446744073709551615#64

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option rv_sym.heap true in
/-- **`grind_check`'s error**: `Err`'s niche and the error into the slot, the return; the Model fails. -/
theorem err_okE (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hk : ∀ r' m', Holds.post env (PostE env t) (TOut Layouts.ResultVecEE.byteSize) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 40 < 2 ^ 64)
    (hM : (Model.readOodRust (regs .x12).toNat 15).run t = none) :
    ∀ R M, EInvE env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hx⟩
  have hF := hinv.2.1.1
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecEE.byteSize]; omega⟩) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecEE.byteSize]; rw [e8]; omega)) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecEE.byteSize]; rw [e16]; omega)) (Tactic.ne_of_toNat (by omega))
  · rw [hM]
    simp only [OodResultAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option hygiene false in
/-- The frame's words `top - 8 k`, as numbers. -/
local macro "tops" : tactic => `(tactic| (
  have e8 : (top + 18446744073709551608#64).toNat + 8 = top.toNat := tsub 8 (by decide) (by omega) (by decide)
  have e16 : (top + 18446744073709551600#64).toNat + 16 = top.toNat := tsub 16 (by decide) (by omega) (by decide)
  have e24 : (top + 18446744073709551592#64).toNat + 24 = top.toNat := tsub 24 (by decide) (by omega) (by decide)
  have e32 : (top + 18446744073709551584#64).toNat + 32 = top.toNat := tsub 32 (by decide) (by omega) (by decide)
  have e40 : (top + 18446744073709551576#64).toNat + 40 = top.toNat := tsub 40 (by decide) (by omega) (by decide)
  have e48 : (top + 18446744073709551568#64).toNat + 48 = top.toNat := tsub 48 (by decide) (by omega) (by decide)
  have e56 : (top + 18446744073709551560#64).toNat + 56 = top.toNat := tsub 56 (by decide) (by omega) (by decide)
  have e64 : (top + 18446744073709551552#64).toNat + 64 = top.toNat := tsub 64 (by decide) (by omega) (by decide)
  have e72 : (top + 18446744073709551544#64).toNat + 72 = top.toNat := tsub 72 (by decide) (by omega) (by decide)
  have e80 : (top + 18446744073709551536#64).toNat + 80 = top.toNat := tsub 80 (by decide) (by omega) (by decide)))

set_option hygiene false in
/-- A comparison of the frame's words, as numbers. -/
local macro "tn" : tactic => `(tactic| omega)

set_option rv_sym.heap true in
/-- **From `next_scalar`'s call**: `Ok` of the point and the scalar, or the error, into the slot; the return. -/
theorem tail_okE (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needN : Nat} (hnN : 80 + needN ≤ need)
    (hns : NextScalar.spec env p L.nextScalar.idx needN) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t t2 : Model.TState} {xs : List E}
    (hk : ∀ r' m', Holds.post env (PostE env t) (TOut Layouts.ResultVecEE.byteSize) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 40 < 2 ^ 64)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hST : Apart (regs .x10) 40 (regs .x11) 360) (hSP : Apart (regs .x10) 40 (m.getMem (regs .x11 + 328#64)) 48)
    (hq : env.Live m (m.getMem (regs .x11 + 328#64)) 48 ∨ top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat)
    (hrun : (Model.readOodRust (regs .x12).toNat 15).run t =
      (Model.TM.nextScalar.run t2).map fun r => ((xs, r.1), r.2)) :
    ∀ R M, CInv env ret top regs m t2 xs R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hF := hinv.2.1.1
  have hTM := hinv.2.2.1
  have hV := hinv.2.2.2.2
  obtain ⟨-, -, hs8, hs16, hs24, hs32⟩ := hinv.2.1
  rv_intro hinv
  rv_sym hp with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hns t2]
  all_goals
    have hlay := env.layout
    tops
  all_goals try tn
  all_goals
    have hk3 : ∀ a : Word, top.toNat ≤ a.toNat + 80 →
        (a.toNat + 56 < top.toNat ∨ top.toNat ≤ a.toNat + 32) → a.toNat < top.toNat →
        m1.getMem a = M.getMem a := fun a h1 h3 h2 =>
      keep_ns hret1_14 (by tn) (by tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.ResultE.byteSize]; tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inl (by omega)) hTl
  all_goals
    have hs8' : m1.getMem (top + 18446744073709551608#64) = ret := (hk3 _ (by tn) (by tn) (by tn)).trans hs8
    have hs16' : m1.getMem (top + 18446744073709551600#64) = regs .x8 := (hk3 _ (by tn) (by tn) (by tn)).trans hs16
    have hs24' : m1.getMem (top + 18446744073709551592#64) = regs .x9 := (hk3 _ (by tn) (by tn) (by tn)).trans hs24
    have hs32' : m1.getMem (top + 18446744073709551584#64) = regs .x18 := (hk3 _ (by tn) (by tn) (by tn)).trans hs32
  all_goals try exact hs8'
  all_goals
    have hF2 : env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m m1 := by
      refine Env.Frame.trans hF hret1_14 (by tn) fun b hb => ?_
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultE.byteSize] at hb
      rcases hb with hb | hb | hb
      · exact Or.inl ⟨by tn, by tn⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    have o : ∀ k : Nat, k < 40 → TOut Layouts.ResultVecEE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by simp only [Layouts.ResultVecEE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega⟩
    have nn : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk =>
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
    have o0 : TOut Layouts.ResultVecEE.byteSize regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecEE.byteSize]; omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have hlim' : env.stackLimit.toNat ≤ top.toNat := by omega
    have ht : ∀ k : Nat, k < 40 → top.toNat ≤ (regs .x10 + BitVec.ofNat 64 k).toNat := fun k hk => by
      rw [toNat_add_ofNat (by omega)]; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
  all_goals try simp only [hs16', hs24', hs32']
  -- the frame and the static data
  all_goals try (exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out
    (Tactic.frame_out hF2 o0 n0) (o 8 (by omega)) (nn 8 (by omega))) (o 16 (by omega)) (nn 16 (by omega)))
    (o 24 (by omega)) (nn 24 (by omega))) (o 32 (by omega)) (nn 32 (by omega)))
  all_goals try (exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF2 o0 n0) (o 8 (by omega))
    (nn 8 (by omega))) (o 16 (by omega)) (nn 16 (by omega)))
  all_goals try (exact static_store (static_store (static_store (static_store (static_store hret1_15 hlim' hS)
    hlim' (ht 8 (by omega))) hlim' (ht 16 (by omega))) hlim' (ht 24 (by omega))) hlim' (ht 32 (by omega)))
  all_goals try (exact static_store (static_store (static_store hret1_15 hlim' hS) hlim'
    (ht 8 (by omega))) hlim' (ht 16 (by omega)))
  -- the payload: `next_scalar`'s error, or the point's capacity
  all_goals
    refine ⟨?_, fun hneg => ?_⟩
    rotate_right
    have f8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have f16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne0 : ∀ k : Nat, 0 < k → k < 40 → regs .x10 ≠ regs .x10 + BitVec.ofNat 64 k := fun k h0 hk =>
      ne_add_self (n := 40) (by omega) h0 hk
    first
    | (rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
       rcases hn : StateT.run Model.TM.nextScalar t2 with _ | ⟨v, t3⟩ <;> rw [hn] at hret1_16
       · have h8 := NextScalar.err_none hret1_16
         simp only [BitVec.add_assoc, BitVec.reduceAdd, Layouts.ResultUnit.Ok.tag] at h8 ⊢
         exact h8
       · exact absurd (NextScalar.tag_some hret1_16.1) hc)
    | (rw [MachineState.getMem_setMem_ne (hne0 32 (by omega) (by omega)),
         MachineState.getMem_setMem_ne (hne0 24 (by omega) (by omega)),
         MachineState.getMem_setMem_ne (hne0 16 (by omega) (by omega)),
         MachineState.getMem_setMem_ne (hne0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq,
         hk3 _ (by tn) (by tn) (by tn)] at hneg
       exact absurd hneg (freshVecE_cap hV))
  -- the result
  all_goals
    unfold OodPost
    rw [hrun]
    have f8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have f16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    rcases hn : StateT.run Model.TM.nextScalar t2 with _ | ⟨v, t3⟩ <;> rw [hn] at hret1_16 <;>
      simp only [Option.map_some, Option.map_none]
  -- `Ok` against the Model's error, and the error against its `Ok`
  all_goals try (exact absurd ((NextScalar.tag_none hret1_16).symm.trans hc) (by decide))
  all_goals try (exact absurd (NextScalar.tag_some hret1_16.1) hc)
  all_goals try (simp only [OodResultAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero]
                 rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
                   MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq])
  -- `Ok`: the point and the scalar
  obtain ⟨hres, hT3⟩ := hret1_16
  have h0 := NextScalar.limbs_some hres
  rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551560#64 + 8#64 : Word) = 18446744073709551568#64
    by decide, show (18446744073709551560#64 + 16#64 : Word) = 18446744073709551576#64 by decide] at h0
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hh1 : HeapKept env M m1 := heap_ns hret1_14 hnM
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)
  have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
  have hh2 := fun v0 v1 v2 v3 v4 => heapKept_store (v := v4) (heapKept_store (v := v3) (heapKept_store (v := v2)
    (heapKept_store (v := v1) (heapKept_store (v := v0) (heapKept_refl (env := env) (m := m1)) hlim' hS hnx1) hlim'
    (ht 8 (by omega)) hnx1) hlim' (ht 16 (by omega)) hnx1) hlim' (ht 24 (by omega)) hnx1) hlim' (ht 32 (by omega)) hnx1
  have hne : ∀ j k : Nat, j < 40 → k < 40 → j ≠ k → regs .x10 + BitVec.ofNat 64 j ≠ regs .x10 + BitVec.ofNat 64 k :=
    fun j k hj hk h => add_ne_add (n := 40) (by omega) hj hk h
  have hne0 : ∀ k : Nat, 0 < k → k < 40 → regs .x10 ≠ regs .x10 + BitVec.ofNat 64 k := fun k h0 hk =>
    ne_add_self (n := 40) (by omega) h0 hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (hne0 32 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne0 24 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq, hk3 _ (by tn)
      (by tn) (by tn)]
    exact freshVecE_cap hV
  · simp only [Layouts.ResultVecEE.Ok.f0, Layouts.VecEE.f0, Nat.add_zero, BitVec.add_zero]
    refine freshVecE_move hV (HeapKept.trans hh1 (hh2 _ _ _ _ _)) ?_ ?_ ?_
    · rw [MachineState.getMem_setMem_ne (hne0 32 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne0 24 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne0 16 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq,
        hk3 _ (by tn) (by tn) (by tn)]
    · rw [MachineState.getMem_setMem_ne (hne 8 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne 8 24 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq,
        hk3 _ (by tn) (by tn) (by tn), BitVec.add_assoc]
      rfl
    · rw [MachineState.getMem_setMem_ne (hne 16 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq,
        hk3 _ (by tn) (by tn) (by tn), BitVec.add_assoc]
      rfl
  · simp only [EAt, Layouts.ResultVecEE.Ok.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, Nat.zero_add,
      BitVec.add_zero, BitVec.add_assoc]
    rw [show (24#64 + 8#64 : Word) = 32#64 by decide]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (hne 24 32 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
      exact h0.1
    · rw [MachineState.getMem_setMem_eq]; exact h0.2
  · have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
    have hq1 : m1.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) := by
      rw [keep_ns (a := regs .x11 + 328#64) hret1_14 (by tn) (by tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.ResultE.byteSize]; tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inr ⟨by omega, by omega⟩) hTl]
      exact hinv_20
    have hnT : ∀ k : Nat, k < 40 → ¬ InRange (regs .x11) Layouts.Transcript.byteSize (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk h => by
        unfold InRange at h; unfold Apart at hST; rw [toNat_add_ofNat (by omega)] at h
        simp only [Layouts.Transcript.byteSize] at h; omega
    have hnP : ∀ k : Nat, k < 40 → ¬ InRange (m1.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize
        (regs .x10 + BitVec.ofNat 64 k) := fun k hk h => by
      rw [hq1] at h
      unfold InRange at h; unfold Apart at hSP; rw [toNat_add_ofNat (by omega)] at h
      simp only [Layouts.Proof.byteSize] at h; omega
    refine hT3.keep (by simpa using hTl) ?_ ?_ (hh2 _ _ _ _ _)
    · exact keeps_store (keeps_store (keeps_store (keeps_store (keeps_store keeps_refl
        (by simpa using hnT 0 (by omega))) (hnT 8 (by omega))) (hnT 16 (by omega))) (hnT 24 (by omega)))
        (hnT 32 (by omega))
    · exact keeps_store (keeps_store (keeps_store (keeps_store (keeps_store keeps_refl
        (by simpa using hnP 0 (by omega))) (hnP 8 (by omega))) (hnP 16 (by omega))) (hnP 24 (by omega)))
        (hnP 32 (by omega))


set_option rv_sym.heap true in
/-- **`read_ood` keeps its contract**, with its 80-byte frame and its callees' stack. -/
theorem okE (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needG needS needN : Nat} (hnG : 80 + needG ≤ need)
    (hnS : 80 + needS ≤ need) (hnN : 80 + needN ≤ need) (hgc : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Samples.spec env p L.samples.idx needS) (hns : NextScalar.spec env p L.nextScalar.idx needN) :
    specE env p i need := by
  intro t
  rv_auto hp stop [2] with [hL]
  have hlay := env.layout
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 40 < 2 ^ 64 := by simpa using hpre_10
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hST : Apart (regs .x10) 40 (regs .x11) 360 := by simpa [Apart] using hpre_12
  have hSP : Apart (regs .x10) 40 (m.getMem (regs .x11 + 328#64)) 48 := by simpa [Apart, proofAddr] using hpre_13
  have hq : env.Live m (m.getMem (regs .x11 + 328#64)) 48 ∨ top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat := by
    simpa [proofAddr, hpre_2] using hpre_11
  have herr := fun hM => err_okE (L := L) hp hk hpre_3 (by omega) hS hSn hM
  have htail := fun t2 xs hrun => tail_okE (t := t) (t2 := t2) (xs := xs) hp hL hnN hns hk hpre_3 hpre_14 hpre_5 hS hSn
    hT hTl hST hSP hq hrun
  rv_sym hp stop [28, 46] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    using [hgc t, hsa (st1 t)]
  all_goals
    have hS80 : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    have hst : ∀ c : Word, Tactic.slotOk 80 c = true → (top + c).toNat < top.toNat := fun c hc => Tactic.slot_lt hS80 hc
    have hlo : ∀ c : Word, Tactic.slotOk 80 c = true → env.stackLimit.toNat ≤ (top + c).toNat :=
      fun c hc => Tactic.slot_ge hS80 hc
    tops
  -- `grind_check`'s precondition: the transcript through the prologue's stores
  · rw [hpre_2] at hpre_7 hpre_11
    refine hpre_6.stack hpre_8 hpre_7 hpre_11 hpre_5 fun b hb => ?_
    rcases hb with hb | hb
    · simp (disch := exact Nat.lt_of_lt_of_le hb (hlo _ rfl)) only [getMem_setMem_gt]
    · simp (disch := exact Nat.lt_of_lt_of_le (hst _ rfl) hb) only [getMem_setMem_lt]
  -- after `grind_check`: what it kept
  all_goals
    have hk1 : ∀ a : Word, top.toNat ≤ a.toNat + 80 → a.toNat < top.toNat →
        m1.getMem a = MachineState.getMem (((((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18))) a := fun a h1 h2 =>
      keep_gc hret1_14 (by omega) (by omega) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (Or.inl (by omega)) hTl
    have hF1 : env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m m1 := by
      refine Env.Frame.trans (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
        (Env.Frame.refl hpre_5) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl)
        (hst _ rfl)) hret1_14 (by omega) fun b hb => ?_
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb
      rcases hb with hb | hb
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    have hs1 : ∀ c : Word, Tactic.slotOk 32 c = true → m1.getMem (top + c) = MachineState.getMem
        (((((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18))) (top + c) := fun c hc =>
      hk1 _ (by have := slot_ge_sub (k := 32) hS80 (by decide) hc; omega)
        (Tactic.slot_lt (by omega : env.stackLimit.toNat + 32 ≤ top.toNat) hc)
    have hq1 : m1.getMem (regs .x11 + 328#64) = MachineState.getMem m (regs .x11 + 328#64) := by
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      rw [keep_gc (a := regs .x11 + 328#64) hret1_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inr ⟨by omega, by omega⟩) hTl]
      simp (disch := exact Nat.lt_of_lt_of_le (hst _ rfl) (by omega)) only [getMem_setMem_lt]
    have hn1 : (env.next m).toNat ≤ (env.next m1).toNat := hF1.1
  -- `samples`' precondition
  · obtain ⟨t1, hg, hT1⟩ := gc_ok hret1_16 hc
    rw [st1_eq hg]; exact hT1
  · unfold proofAddr; simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize]; rw [hq1]
    rcases hq with hl | hl
    · left; unfold Env.Live at hl ⊢; omega
    · right; omega
  · unfold Apart at hSP ⊢; unfold proofAddr
    simp only [Layouts.Transcript.proof, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize,
      Layouts.Proof.byteSize]
    rw [hq1]
    rcases hq with hl | hl
    · unfold Env.Live at hl; omega
    · omega
  -- after `samples`: on to `next_scalar`'s call
  · obtain ⟨t1, hg, -⟩ := gc_ok hret1_16 hc
    obtain ⟨xs, t2, hs, -⟩ := Model.samples_some (regs .x12).toNat (st1 t)
    obtain ⟨hV, hT2⟩ := hret2_16 xs t2 hs
    rw [st1_eq hg] at hs
    have hk2 : ∀ a : Word, top.toNat ≤ a.toNat + 56 → a.toNat < top.toNat → m2.getMem a = m1.getMem a :=
      fun a h1 h2 => keep_ns hret2_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize]; omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inl (by omega)) hTl
    have hq2 : m2.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) := by
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      rw [keep_ns (a := regs .x11 + 328#64) hret2_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize]; omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inr ⟨by omega, by omega⟩) hTl, hq1]
    have hs2 : ∀ c : Word, Tactic.slotOk 32 c = true → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc =>
      hk2 _ (by have := slot_ge_sub (k := 32) hS80 (by decide) hc; omega)
        (Tactic.slot_lt (by omega : env.stackLimit.toNat + 32 ≤ top.toNat) hc)
    have hF2 : env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m m2 := by
      refine Env.Frame.trans hF1 hret2_14 (by omega) fun b hb => ?_
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at hb
      rcases hb with hb | hb | hb
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    refine htail t2 xs (run_some hg hs) _ _ ⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close⟩,
      ⟨hF2, hret2_15, ?_, ?_, ?_, ?_⟩, hT2, hq2, freshVecE_mono hn1 hV⟩
    all_goals
      rw [hs2 _ rfl, hs1 _ rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  -- `grind_check`'s error
  · refine herr (run_none_gc (gc_err hret1_16 hc)) _ _ ⟨⟨⟨by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close⟩,
      ⟨hF1, hret1_15, ?_, ?_, ?_, ?_⟩, by rv_close⟩, ?_⟩
    rotate_right
    · exact hc
    all_goals
      rw [hs1 _ rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Whir.ReadOodPE

/-- info: 'Rv64mc.Proof.Whir.ReadOodPE.okE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.ReadOodPE.okE
