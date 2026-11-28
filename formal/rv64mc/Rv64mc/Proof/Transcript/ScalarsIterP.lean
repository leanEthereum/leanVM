/-
  Rv64mc.Proof.Transcript.ScalarsIterP

  `next_scalars`' iterator (`GenericShunt<Map<Range<usize>, _>, _>::next`) against its partial contract
  (`Spec.Transcript.ScalarsIter.spec`), over `next_scalar`'s. With the range exhausted it returns `None`; otherwise
  it advances the start, calls `next_scalar` into its own stack with the transcript through the start's store and
  the prologue's (`TranscriptAt.keep`, `TranscriptAt.stack`), and copies `Some` of the scalar into the slot or the
  error into the residual, each against the Model's `nextScalar`.

  ## Main results

  * `ok`
-/

import Rv64mc.Spec.Transcript.ScalarsIter
import Rv64mc.Proof.Transcript.NextScalar
import Rv64mc.Proof.Whir.ReadOodP.Defs
import Rv64mc.Gen.Tmpl.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.ScalarsIterP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.ScalarsIter
open Rv64mc.Proof.Transcript
open Rv64mc.Proof.Whir.ReadOodP (keep_ns heap_ns tsub)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The state before `next_scalar`'s call (instruction 24): the registers, the frame writing at most `Out`, the saved
    registers' slots, the transcript through the start's store, the start advanced, the proof's address and the
    residual's word kept. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x10 ∧ R .x9 = m.getMem (regs .x11 + 24#64) ∧
    R .x12 = m.getMem (regs .x11) ∧ R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top (Out regs m) m M ∧ env.Static M ∧ M.getMem (top + 18446744073709551608#64) = ret ∧
    M.getMem (top + 18446744073709551600#64) = regs .x8 ∧ M.getMem (top + 18446744073709551592#64) = regs .x9 ∧
    TranscriptAt env M (m.getMem (regs .x11)) t ∧
    M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) + 1#64 ∧
    M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) ∧
    M.getMem (m.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64))

set_option rv_sym.heap true in
/-- **From `next_scalar`'s call**: `Some` of the scalar into the slot, or the error into the residual and `None`. -/
theorem tail_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needN : Nat} (hnN : 48 + needN ≤ need)
    (hns : NextScalar.spec env p L.nextScalar.idx needN) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hk : ∀ r' m', Holds.post env (Post env t) Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hT : top.toNat ≤ (m.getMem (regs .x11)).toNat) (hTl : (m.getMem (regs .x11)).toNat + 360 < 2 ^ 64)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSl : (regs .x10).toNat + 24 < 2 ^ 64)
    (hX : top.toNat ≤ (regs .x11).toNat) (hXl : (regs .x11).toNat + 32 < 2 ^ 64)
    (hR : top.toNat ≤ (m.getMem (regs .x11 + 24#64)).toNat)
    (hRl : (m.getMem (regs .x11 + 24#64)).toNat + 16 < 2 ^ 64)
    (hq : env.Live m (m.getMem (m.getMem (regs .x11) + 328#64)) 48 ∨
      top.toNat ≤ (m.getMem (m.getMem (regs .x11) + 328#64)).toNat)
    (hST : Apart (regs .x10) 24 (m.getMem (regs .x11)) 360)
    (hSP : Apart (regs .x10) 24 (m.getMem (m.getMem (regs .x11) + 328#64)) 48)
    (hXT : Apart (regs .x11) 32 (m.getMem (regs .x11)) 360)
    (hRT : Apart (m.getMem (regs .x11 + 24#64)) 16 (m.getMem (regs .x11)) 360)
    (hRP : Apart (m.getMem (regs .x11 + 24#64)) 16 (m.getMem (m.getMem (regs .x11) + 328#64)) 48)
    (hSX : Apart (regs .x10) 24 (regs .x11) 32) (hRS : Apart (m.getMem (regs .x11 + 24#64)) 16 (regs .x10) 24)
    (hRX : Apart (m.getMem (regs .x11 + 24#64)) 16 (regs .x11) 32)
    (hlt : m.getMem (regs .x11 + 8#64) < m.getMem (regs .x11 + 16#64)) :
    ∀ R M, CInv env ret top regs m t R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_intro hinv
  rv_sym hp with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)] using [hns t]
  all_goals
    have hlay := env.layout
    unfold Apart at hST hSP hXT hRT hRP hSX hRS hRX
    have e8 : (top + 18446744073709551608#64).toNat + 8 = top.toNat := tsub 8 (by decide) (by omega) (by decide)
    have e16 : (top + 18446744073709551600#64).toNat + 16 = top.toNat := tsub 16 (by decide) (by omega) (by decide)
    have e24 : (top + 18446744073709551592#64).toNat + 24 = top.toNat := tsub 24 (by decide) (by omega) (by decide)
    have e48 : (top + 18446744073709551568#64).toNat + 48 = top.toNat := tsub 48 (by decide) (by omega) (by decide)
    have hk3 : ∀ a : Word, top.toNat ≤ a.toNat + 24 → (a.toNat < (m.getMem (regs .x11)).toNat ∨
        (m.getMem (regs .x11)).toNat + 328 ≤ a.toNat ∧ a.toNat ≠ (m.getMem (regs .x11)).toNat + 336) →
        m1.getMem a = M.getMem a := fun a h1 h2 =>
      keep_ns hret1_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.ResultE.byteSize]; omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h2 hTl
    have hs8 : m1.getMem (top + 18446744073709551608#64) = ret := (hk3 _ (by omega) (Or.inl (by omega))).trans hinv_17
    have hs16 : m1.getMem (top + 18446744073709551600#64) = regs .x8 :=
      (hk3 _ (by omega) (Or.inl (by omega))).trans hinv_18
    have hs24 : m1.getMem (top + 18446744073709551592#64) = regs .x9 :=
      (hk3 _ (by omega) (Or.inl (by omega))).trans hinv_19
    have hx8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hst8 : m1.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) + 1#64 :=
      (hk3 _ (by omega) (by omega)).trans hinv_21
    have hres : m1.getMem (m.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)) :=
      (hk3 _ (by omega) (by omega)).trans hinv_23
    have hF2 : env.Frame top (Out regs m) m m1 := by
      refine Env.Frame.trans hinv_15 hret1_14 (by omega) fun b hb => ?_
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultE.byteSize] at hb
      rcases hb with hb | hb | hb
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  all_goals try exact hs8
  all_goals
    refine ⟨⟨by simp only [Tactic.rf], by simp only [Tactic.rf]; exact hs16, by simp only [Tactic.rf]; exact hs24,
      by simp only [Tactic.rf], by simp only [Tactic.rf], by simp only [Tactic.rf], by simp only [Tactic.rf],
      by simp only [Tactic.rf], by simp only [Tactic.rf], by simp only [Tactic.rf], by simp only [Tactic.rf],
      by simp only [Tactic.rf], by simp only [Tactic.rf]⟩, ?_, ?_, fun _ => ⟨?_, ?_⟩,
      fun h => absurd h (BitVec.not_le.2 hlt)⟩
    all_goals try (simp only [shuntStart, shuntRes, shuntT, Step])
  all_goals
    have f8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have f16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have g8 : (m.getMem (regs .x11 + 24#64) + 8#64).toNat = (m.getMem (regs .x11 + 24#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have hO : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → Out regs m b :=
      fun b h1 h2 => Or.inl ⟨h1, by simp only [Layouts.OptionE.byteSize]; omega⟩
    have hOR : ∀ b : Word, (m.getMem (regs .x11 + 24#64)).toNat ≤ b.toNat →
        b.toNat < (m.getMem (regs .x11 + 24#64)).toNat + 16 → Out regs m b :=
      fun b h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  -- `Some`: the frame, the static data, the start, the step
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF2 (hO (regs .x10 + 8#64) (by omega) (by omega))
      (Tactic.ne_of_toNat (by omega))) (hO (regs .x10 + 16#64) (by omega) (by omega)) (Tactic.ne_of_toNat (by omega)))
      (hO (regs .x10) (by omega) (by omega)) (Tactic.ne_of_toNat (by omega))
  · exact static_store (static_store (static_store hret1_15 hlim (by omega)) hlim (by omega)) hlim (by omega)
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hst8
  · rcases hn : StateT.run Model.TM.nextScalar t with _ | ⟨v, t'⟩ <;> rw [hn] at hret1_16
    · exact absurd (NextScalar.tag_none hret1_16) hc
    obtain ⟨hR', hT'⟩ := hret1_16
    have h0 := NextScalar.limbs_some hR'
    rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551568#64 + 8#64 : Word) = 18446744073709551576#64
      by decide, show (18446744073709551568#64 + 16#64 : Word) = 18446744073709551584#64 by decide] at h0
    have q328 : (m.getMem (regs .x11) + 328#64).toNat = (m.getMem (regs .x11)).toNat + 328 :=
      toNat_add_ofNat (by omega)
    have hq1 : m1.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) :=
      (hk3 _ (by omega) (Or.inr ⟨by omega, by omega⟩)).trans hinv_22
    have hne : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
    have hne' : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    have hne'' : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    dsimp only
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, BitVec.add_zero]
      rw [MachineState.getMem_setMem_eq]
    · simp only [Layouts.OptionE.Some.f0, Layouts.E.c0, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_ne hne'', MachineState.getMem_setMem_eq]
      exact h0.1
    · simp only [Layouts.OptionE.Some.f0, Layouts.E.c1]
      rw [show regs .x10 + 8#64 + 8#64 = regs .x10 + 16#64 by rw [BitVec.add_assoc]; rfl,
        MachineState.getMem_setMem_ne hne'.symm, MachineState.getMem_setMem_eq]
      exact h0.2
    · refine hT'.keep (by simpa using hTl) ?_ ?_ (heapKept_store (heapKept_store (heapKept_store heapKept_refl
        hlim (by omega) hret1_14.2.1) hlim (by omega) hret1_14.2.1) hlim hS hret1_14.2.1)
      · exact keeps_store (keeps_store (keeps_store keeps_refl
          fun h => by unfold InRange at h; simp only [Layouts.Transcript.byteSize, f8] at h; omega)
          (fun h => by unfold InRange at h; simp only [Layouts.Transcript.byteSize, f16] at h; omega))
          (fun h => by unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega)
      · simp only [Layouts.Transcript.proof]
        rw [hq1]
        exact keeps_store (keeps_store (keeps_store keeps_refl
          fun h => by unfold InRange at h; simp only [Layouts.Proof.byteSize, f8] at h; omega)
          (fun h => by unfold InRange at h; simp only [Layouts.Proof.byteSize, f16] at h; omega))
          (fun h => by unfold InRange at h; simp only [Layouts.Proof.byteSize] at h; omega)
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hres]
  -- `None` and the error: the frame, the static data, the start, the step
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF2
      (hOR (m.getMem (regs .x11 + 24#64)) (by omega) (by omega)) (Tactic.ne_of_toNat (by omega)))
      (hOR (m.getMem (regs .x11 + 24#64) + 8#64) (by omega) (by omega)) (Tactic.ne_of_toNat (by omega)))
      (hO (regs .x10) (by omega) (by omega)) (Tactic.ne_of_toNat (by omega))
  · exact static_store (static_store (static_store hret1_15 hlim (by omega)) hlim (by omega)) hlim (by omega)
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hst8
  · rcases hn : StateT.run Model.TM.nextScalar t with _ | ⟨v, t'⟩ <;> rw [hn] at hret1_16
    · have he := NextScalar.err_none hret1_16
      rw [BitVec.add_assoc, show (18446744073709551568#64 + 8#64 : Word) = 18446744073709551576#64 by decide] at he
      dsimp only
      refine ⟨?_, ?_⟩
      · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero]
        rw [MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
        simpa [Layouts.ResultUnit.Ok.tag] using he
    · exact absurd ((NextScalar.tag_some hret1_16.1).symm.trans hc) (by decide)

set_option rv_sym.heap true in
/-- **`next_scalars`' iterator keeps its contract**, with its 48-byte frame and `next_scalar`'s stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needN : Nat} (hnN : 48 + needN ≤ need)
    (hns : NextScalar.spec env p L.nextScalar.idx needN) : spec env p i need := by
  intro t
  rv_auto hp stop [24] with [hL]
  all_goals
    simp only [shuntT, shuntRes, proofAddr, Layouts.Transcript.proof, Layouts.Transcript.byteSize,
      Layouts.OptionE.byteSize, Layouts.Proof.byteSize] at hpre_6 hpre_7 hpre_8 hpre_9 hpre_11 hpre_14 hpre_15
    simp only [shuntT, shuntRes, proofAddr, Layouts.Transcript.proof, Layouts.Transcript.byteSize,
      Layouts.OptionE.byteSize, Layouts.Proof.byteSize] at hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21
    simp only [shuntRes, Layouts.OptionE.byteSize] at hpre_22 hpre_23 hpre_24
    rw [hpre_2] at hpre_7 hpre_9 hpre_10 hpre_12 hpre_14
    have hlay := env.layout
    have hS48 : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    have e8 : (top + 18446744073709551608#64).toNat + 8 = top.toNat := tsub 8 (by decide) (by omega) (by decide)
    have e16 : (top + 18446744073709551600#64).toNat + 16 = top.toNat := tsub 16 (by decide) (by omega) (by decide)
    have e24 : (top + 18446744073709551592#64).toNat + 24 = top.toNat := tsub 24 (by decide) (by omega) (by decide)
    have e48 : (top + 18446744073709551568#64).toNat + 48 = top.toNat := tsub 48 (by decide) (by omega) (by decide)
    have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have q328 : (MachineState.getMem m (regs .x11) + 328#64).toNat = (MachineState.getMem m (regs .x11)).toNat + 328 :=
      toNat_add_ofNat (by omega)
    have hsk : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat →
        (((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
          (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem b = m.getMem b := fun b hb => by
      rcases hb with hb | hb
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hq3 : ProofSafe env m top (MachineState.getMem m (regs .x11)) := by
      unfold ProofSafe proofAddr; simpa using hpre_9
    have hT3 := hpre_6.stack (by simpa using hpre_8) hpre_7 hq3 hpre_5 hsk
    have hn3 : env.next (((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) = env.next m :=
      hsk _ (Or.inl (by omega))
    have hp4 : ∀ v : Word, ((((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (regs .x11 + 8#64) v).getMem (MachineState.getMem m (regs .x11) + 328#64) =
        MachineState.getMem m (MachineState.getMem m (regs .x11) + 328#64) := fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hsk _ (Or.inr (by omega))]
  -- the range exhausted: `None`
  · exact Tactic.frame_out (by rv_close) (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.OptionE.byteSize]; omega⟩)
      (Tactic.ne_of_toNat (by omega))
  · intro _
    have hne : ∀ b : Word, top.toNat ≤ b.toNat → (b.toNat + 8 ≤ (regs .x10).toNat ∨
        (regs .x10).toNat + 8 ≤ b.toNat) → b ≠ regs .x10 := fun b h1 h2 => Tactic.ne_of_toNat (by omega)
    refine ⟨?_, hT3.keep (by simpa using hpre_8) (keeps_store keeps_refl fun h => by
        unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega)
      (keeps_store keeps_refl fun h => ?_)
      (heapKept_store (top := top) heapKept_refl (by omega) hpre_10 (by rw [hn3]; omega)), ?_⟩
    · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero]
      rw [MachineState.getMem_setMem_eq]
    · unfold InRange at h; simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize] at h
      rw [hsk _ (Or.inr (by omega))] at h
      rcases hpre_9 with h9 | h9
      · unfold Env.Live at h9; omega
      · omega
    · simp only [shuntRes]
  -- the range not exhausted: on to `next_scalar`'s call
  · refine tail_ok hp hL hnN hns hk hpre_3 hpre_25 hpre_5 hpre_7 (by simpa using hpre_8) hpre_10
      (by simpa using hpre_11) hpre_12 hpre_13 hpre_14 hpre_15 hpre_9 hpre_16 hpre_17 hpre_18 hpre_20 hpre_21
      hpre_22 hpre_23 hpre_24 hc _ _
      ⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
        by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, ?_, by rv_close, by rv_close,
        by rv_close, by rv_close, ?_, MachineState.getMem_setMem_eq, hp4 _, ?_⟩
    · exact Tactic.frame_out (by rv_close) (Or.inr (Or.inl rfl)) (Tactic.ne_of_toNat (by omega))
    · refine hT3.keep (by simpa using hpre_8) (keeps_store keeps_refl fun h => by
        unfold InRange at h; simp only [Layouts.Transcript.byteSize, x8] at h; omega)
        (keeps_store keeps_refl fun h => ?_)
        (heapKept_store (top := top) (b := regs .x11 + 8#64) heapKept_refl (by omega) (by omega) (by rw [hn3]; omega))
      unfold InRange at h; simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize, x8] at h
      rw [hsk _ (Or.inr (by omega))] at h
      rcases hpre_9 with h9 | h9
      · unfold Env.Live at h9; omega
      · omega
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hsk _ (Or.inr hpre_14)]

end Rv64mc.Proof.Transcript.ScalarsIterP

/-- info: 'Rv64mc.Proof.Transcript.ScalarsIterP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.ScalarsIterP.ok
