/-
  Rv64mc.Proof.Whir.ReadOodP.Tail

  `read_ood` from `next_scalar`'s call (instruction 46) to its return: the scalar's `Ok` with the point `samples`
  left at `sp` into the slot, or the error, each against the Model's `nextScalar` after `samples` (`tail_ok`).

  ## Main definitions

  * `CInv`

  ## Main results

  * `tail_ok`
-/

import Rv64mc.Proof.Whir.ReadOodP.Defs
import Rv64mc.Proof.Transcript.NextScalar

namespace Rv64mc.Proof.Whir.ReadOodP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.ReadOod (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The state before `next_scalar`'s call (instruction 46): `BaseR`, `BaseQ`, the transcript the Model's `t2` with
    its proof's address kept, the point `xs` a fresh vector at `sp`. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t2 : Model.TState) (xs : List E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ BaseQ env ret top regs m M ∧ TranscriptAt env M (regs .x11) t2 ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    Spec.Multilinear.FreshVecE env m M (top + 18446744073709551536#64) xs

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
theorem tail_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needN : Nat} (hnN : 80 + needN ≤ need)
    (hns : NextScalar.spec env p L.nextScalar.idx needN) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t t2 : Model.TState} {xs : List E}
    (hk : ∀ r' m', Holds.post env (OodPost env t) (TOut Layouts.ResultVecEE.byteSize) ret top regs m r' m' →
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

end Rv64mc.Proof.Whir.ReadOodP
