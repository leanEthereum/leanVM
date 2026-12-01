/-
  Rv64mc.Proof.Transcript.NextScalarEB

  `Transcript::next_scalar` with no abort and its error word (`specE`): `NextScalarB.specB` with `NextErrB.ErrTwo`
  of its slot besides, where the tag is not `Ok`'s `0`, the word after it `2` (`VerifierError::StreamExhausted`).
  The code copies `next`'s error into the slot, so the proof is `NextScalarB`'s, `next` through `NextErrB.specE`
  and the state after its return carrying its error word (`TailInvE`).

  ## Main definitions

  * `PostE`, `specE`, `PostKE`, `TailInvE`, `MidInvE`

  ## Main results

  * `tail_okE`, `mid_okE`, `keptE`, `totalE`, `totalPE`
-/

import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Transcript.NextErrB

namespace Rv64mc.Proof.Transcript.NextScalarEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarT (PreT PostT)
open Rv64mc.Proof.Transcript.NextScalarB (PreB PreBP PostB)
open Rv64mc.Proof.Transcript.NextErrB (ErrTwo)
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalar (Link tmpl)

/-- `NextScalarB.PostB` and the slot's error word `ErrTwo`. -/
def PostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ ErrTwo regs m'

/-- **`Transcript::next_scalar` with no abort and its error word**: `PreB` to `PostE`. -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostE env) (NextScalar.Out Layouts.ResultE.byteSize)

/-- What the run gives: `NextScalarB.PostKB` and `ErrTwo`. -/
def PostKE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NextScalarB.PostKB env regs m r' m' ∧ ErrTwo regs m'

/-- The state after `next` (instruction 11): `NextScalarB.TailInvB`'s conjuncts, and `next`'s error word `2` where
    its tag (at `sp`) is not `0`. -/
def TailInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  NextScalarB.TailInvB env ret top regs m R M ∧
    (M.getMem (top + 18446744073709551552#64) ≠ 0#64 → M.getMem (top + 18446744073709551560#64) = 2#64)

-- the continuation takes `ErrTwo` apart, so that the executor does not try to close it with `PostKB`
set_option rv_sym.heap true in
/-- From `next`'s return: on `Ok`, the value absorbed; the result stored; the return. -/
theorem tail_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 64 + needA ≤ need) (hab : AbsorbB.specB env p L.absorb.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (NextScalarB.PostKB env) (NextScalar.Out Layouts.ResultE.byteSize) ret top regs m
      r' m' → ErrTwo regs m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hw : InWin env (regs .x10) 24)
    (ha8 : (regs .x10).toNat % 8 = 0) (hap : Apart (regs .x10) 24 (regs .x11) 360)
    (hos : env.Owned m top (regs .x10) 24) :
    ∀ R M, TailInvE env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlt := hw.lt
  have := hW.top_le
  have hown := hos.1
  have o0 : NextScalar.Out Layouts.ResultE.byteSize regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by
    simp only [Layouts.ResultE.byteSize]; omega⟩
  have o8 : NextScalar.Out Layouts.ResultE.byteSize regs m (regs .x10 + 8#64) := Or.inl ⟨by
    rw [toNat_add_ofNat (by omega)]; omega, by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultE.byteSize]; omega⟩
  have o16 : NextScalar.Out Layouts.ResultE.byteSize regs m (regs .x10 + 16#64) := Or.inl ⟨by
    rw [toNat_add_ofNat (by omega)]; omega, by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultE.byteSize]; omega⟩
  have n0 : regs .x10 ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  have n8 : regs .x10 + 8#64 ≠ env.nextAddr := hw.ne_next_add (by omega)
  have n16 : regs .x10 + 16#64 ≠ env.nextAddr := hw.ne_next_add (by omega)
  unfold InWin at hw
  unfold Apart at hap
  obtain ⟨hinv, hErr⟩ := hinv
  rv_introT hinv
  have hab' : HoldsT env p L.absorb.idx needA
      (fun regs m => AbsorbT.PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
      (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64) Absorb.Out := hab
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hab']
  · refine hk _ _ ?qq ?ee
    case ee =>
      intro h
      have e08 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      have e016 : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      rw [MachineState.getMem_setMem_ne e016, MachineState.getMem_setMem_ne e08, MachineState.getMem_setMem_eq] at h
      exact absurd rfl h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try rv_closeT
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out ?_ o0 n0) o8 n8) o16 n16
    refine Env.Frame.trans hinv_12 hret1_14 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) fun b hb =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simpa only [Absorb.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hb
  · refine hk _ _ ?qq2 ?ee2
    case ee2 =>
      intro _
      have e816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)
      rw [MachineState.getMem_setMem_ne e816, MachineState.getMem_setMem_eq]
      exact hErr hc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try rv_closeT
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_12 o0 n0) o8 n8) o16 n16

/-- The state before `next`'s call (instruction 9): the registers, the frame, the code, the static data, the saved
    registers' slots, the transcript `TranscriptAtT` and owned, no ground challenge waiting. -/
def MidInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551552#64 ∧ R .x8 = regs .x10 ∧ R .x10 = top + 18446744073709551552#64 ∧
    R .x11 = regs .x11 ∧ R .x19 = regs .x11 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top Tactic.F m M ∧ M.code = m.code ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ TranscriptAtT env M (regs .x11) ∧
    OwnedT env M top (regs .x11) ∧ M.getMem (regs .x11) = 0#64

set_option hygiene false in
/-- A saved register's slot of the frame is kept by `next`, which writes its result's slot and the stream offset. -/
local macro "slot_keep" : tactic => `(tactic| (
  rw [keep1_1 _ (BitVec.le_def.2 (by simp only [hsp, h8, h16, h24, h32, h40]; omega)) (by
    simp only [Next.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp,
      Layouts.ResultE.byteSize, not_or]
    refine ⟨by simp only [h8, h16, h24, h32, h40]; omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    simp only [h8, h16, h24, h32, h40, h336] at this
    omega)]))

set_option rv_sym.heap true in
/-- From `next`'s call to its return. -/
theorem mid_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextErrB.specE env p L.next.idx needN) (hab : AbsorbB.specB env p L.absorb.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (NextScalarB.PostKB env) (NextScalar.Out Layouts.ResultE.byteSize) ret top regs m
      r' m' → ErrTwo regs m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx' : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hw : InWin env (regs .x10) 24)
    (ha8 : (regs .x10).toNat % 8 = 0) (hap : Apart (regs .x10) 24 (regs .x11) 360)
    (hos : env.Owned m top (regs .x10) 24) :
    ∀ R M, MidInvE env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 18, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hT := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rv_introT hinv
  have hnk := HoldsT.and_post (TranscriptOkB.nextKeep (Isa.TContract.mono hnx (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, _⟩, hc⟩ => ⟨⟨ha, hf, hs, hq⟩, hc⟩) fun _ _ _ _ _ _ _ h => h))
    (Stop := fun _ _ _ _ => False) (HoldsT.mono_stop (Isa.TContract.mono hnx (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, _, he⟩, hc⟩ => ⟨⟨ha, hf, hs, he⟩, hc⟩) fun _ _ _ _ _ _ _ h => h)
      (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim)
  rv_symT hp stop [22] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hnk]
  refine tail_okE env p i L hp hL hnA hab hk hstk hnx' hal hW hw ha8 hap hos _ _ ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  iterate 11 · rv_closeT
  all_goals
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hx := hO.1.1
    have hx2 := hO.1.2
    have := env.layout
    have := hinv_14.2.1
    simp only [Layouts.Transcript.byteSize] at hx hx2
    have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  · refine Env.Frame.trans (Env.Frame.trans (Env.Frame.refl hnx') hinv_14 (Nat.le_refl _) fun _ h => h.elim)
      hret1_14 (by omega) fun b hb => ?_
    simp only [Next.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp,
      Layouts.ResultE.byteSize] at hb
    rcases hb with hb | hb
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
  · rw [hret1_32, hinv_15]
  · exact hret1_15
  · slot_keep; exact hinv_17
  · slot_keep; exact hinv_18
  · slot_keep; exact hinv_19
  · slot_keep; exact hinv_20
  · slot_keep; exact hinv_21
  · exact ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact (OwnedT.of_next hO hret1_14.1 hret1_29).sponge
  · exact hret1_30.trans hg
  · rw [show top + 18446744073709551560#64 = top + 18446744073709551552#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact hret1_31

set_option rv_sym.heap true in
/-- **`Transcript::next_scalar` returns `PostKE`.** -/
theorem keptE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextErrB.specE env p L.next.idx needN) (hab : AbsorbB.specB env p L.absorb.idx needA) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x11) = 0#64) (PostKE env)
      (NextScalar.Out Layouts.ResultE.byteSize) := by
  rv_autoT hp stop [18] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  have hT : TranscriptAtT env m (regs .x11) :=
    ⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
  have hO : OwnedT env m top (regs .x11) := hpre_2 ▸ ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩
  refine mid_okE env p i L hp hL hnN hnA hnx hab
    (fun r' m' ⟨⟨ha, hf, hs, hq⟩, hc⟩ he => hk r' m' ⟨⟨ha, hf, hs, hq, he⟩, hc⟩) hpre_3 hpre_5 hpre_26 hpre_27
    hpre_19 hpre_20 hpre_21
    (hpre_2 ▸ ⟨hpre_23, hpre_24⟩) _ _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 21 · rv_closeT
  · refine (hT.frameF hO ?_ hpre_5 (by omega)).1
    rv_closeT
  · refine (hT.frameF hO ?_ hpre_5 (by omega)).2.1
    rv_closeT
  · have hown := TranscriptOkB.owned_lt hO.1 (by decide)
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 64)]
    exact hpre_25

/-- **`Transcript::next_scalar` never aborts and returns `ErrTwo`**, from `keptE` and `NextScalar.Out`'s
    frame (`TranscriptAtT.frameS`). -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextErrB.specE env p L.next.idx needN) (hab : AbsorbB.specB env p L.absorb.idx needA) :
    specE env p i need :=
  Isa.TContract.mono (keptE env p i L hp hL hnN hnA hnx hab)
    (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hg⟩, hE⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1).1
        (NextScalarT.out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2⟩, hg⟩, hE⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **`Transcript::next_scalar` with its error word from `PreBP`**: `totalE`, its precondition strengthened. -/
theorem totalPE {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specE env p i need) :
    HoldsT env p i need (PreBP env) (PostE env) (NextScalar.Out Layouts.ResultE.byteSize) :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.NextScalarEB

/-- info: 'Rv64mc.Proof.Transcript.NextScalarEB.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarEB.totalE
