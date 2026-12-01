/-
  Rv64mc.Proof.Transcript.ScalarsIterEB

  `next_scalars`' iterator with no abort and its exit (`specE`): `ScalarsIterB.specB` with `IterEnd` besides, where
  it returns `None` (its slot's tag `0`), the range was exhausted at entry or the residual holds `2`, the error word
  of `VerifierError::StreamExhausted`, never `Ok`'s niche `-1`. So `next_scalars`' loop, which stops at the first
  `None`, has run over the whole range unless the residual records an error. The proof is `ScalarsIterB`'s,
  `next_scalar` through `NextScalarEB.specE` (its error word), the state after its return carrying that word
  (`TailInvE`) and the exhausted range's branch its comparison (`NoneInvE`).

  ## Main definitions

  * `IterEnd`, `PostE`, `specE`, `PostKE`, `TailInvE`, `MidInvE`, `NoneInvE`

  ## Main results

  * `tailE`, `midE`, `none_okE`, `keptE`, `totalE`, `totalPE`
-/

import Rv64mc.Proof.Transcript.ScalarsIterB
import Rv64mc.Proof.Transcript.NextScalarEB

namespace Rv64mc.Proof.Transcript.ScalarsIterEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.ScalarsIterT (PreT PostT PostK Ctx TailInv MidInv NoneInv out_slot out_res ne_owned
  apart_ne slots3 out_miss)
open Rv64mc.Proof.Transcript.ScalarsIterB (PreB PreBP PostB)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next (Link tmpl)

/-- Where the result is `None` (its tag `0`), the range was exhausted at entry (its end at most its start) or the
    residual (the shunt's fourth word) holds `2`. -/
def IterEnd (regs : Reg → Word) (m : MachineState) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 0#64 →
    (m.getMem (regs .x11 + 16#64)).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat ∨
      m'.getMem (m.getMem (regs .x11 + 24#64)) = 2#64

/-- `ScalarsIterB.PreB`, and the result's slot apart from the residual. -/
def PreE (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ Apart (regs .x10) Layouts.OptionE.byteSize (m.getMem (regs .x11 + 24#64)) 16

/-- `ScalarsIterB.PostB` and `IterEnd`. -/
def PostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ IterEnd regs m m'

/-- **`next_scalars`' iterator with no abort and its exit**: `PreE` to `PostE`, writing at most `ScalarsIter.Out`. -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreE env) (PostE env) ScalarsIter.Out

/-- What the run gives: `ScalarsIterB.PostKB`'s conjuncts and `IterEnd`. -/
def PostKE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ m'.getMem (m.getMem (regs .x11)) = 0#64 ∧ IterEnd regs m m'

/-- `ScalarsIterB.TailInvB`, and `next_scalar`'s error word `2` where its tag (at `sp`) is not `0`. -/
def TailInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ScalarsIterB.TailInvB env ret top regs m R M ∧
    (M.getMem (top + 18446744073709551568#64) ≠ 0#64 → M.getMem (top + 18446744073709551576#64) = 2#64)

set_option hygiene false in
/-- A read through a store apart from it, by the addresses as numbers. -/
local macro "rd_ne" : tactic => `(tactic| (
  intro e; have e' := congrArg BitVec.toNat e
  (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e')
  omega))

-- one `rv_symT` run over both outcomes of the result's tag, each with its three stores, does not fit the default
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- From `next_scalar`'s return: the result's tag read, `Some` of the scalar or the error into the residual. -/
theorem tailE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) ScalarsIter.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnN : 48 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSR : Apart (regs .x10) Layouts.OptionE.byteSize (m.getMem (regs .x11 + 24#64)) 16) :
    ∀ R M, TailInvE env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨hinv, hErr⟩ := hinv
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hwR := hC.wR
  have haR := hC.aR
  have hST := hC.apST
  have hRT := hC.apRT
  have hSA := hC.apSA
  have hoS := hC.oS
  have hoR := hC.oR
  have hRA := hC.apRA
  have hwT := hC.tT.2.1
  have hlS := hwS.lt
  have hlR := hwR.lt
  rv_symT hp with [(by omega : env.stackLimit.toNat + 48 ≤ top.toNat)]
  all_goals
    have hlT := hwT.lt
    have hap := hST
    have hap' := hRT
    unfold Apart at hap hap'
    simp only [Layouts.OptionE.byteSize, Layouts.Transcript.byteSize] at hap hap' hlS hlT
  -- `Some`: the value and the tag stored into the slot
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_14 (out_slot (k := 8) (by omega) hlS)
      (hwS.ne_next_add (o := 8) (by decide))) (out_slot (k := 16) (by omega) hlS)
      (hwS.ne_next_add (o := 16) (by decide)))
      (by simpa using out_slot (m := m) (k := 0) (by omega) hlS)
      (hwS.ne_next (Nat.le_refl _) (by simp only [Layouts.OptionE.byteSize]; omega))
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_22
    all_goals rd_ne
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_23
    all_goals rd_ne
  · intro _
    refine ⟨hinv_25, ?_⟩
    have hlA := hC.wA.lt
    unfold Apart at hSA
    simp only [Layouts.OptionE.byteSize] at hSA
    rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_24
    all_goals rd_ne
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_26
    all_goals rd_ne
  -- `None`: the error stored into the residual, the tag into the slot
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_14
      (by simpa using out_res (m := m) (regs := regs) (k := 0) (by omega) hlR)
      (hwR.ne_next (Nat.le_refl _) (by omega))) (out_res (k := 8) (by omega) hlR)
      (hwR.ne_next_add (o := 8) (by decide)))
      (by simpa using out_slot (m := m) (k := 0) (by omega) hlS)
      (hwS.ne_next (Nat.le_refl _) (by simp only [Layouts.OptionE.byteSize]; omega))
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_22
    all_goals rd_ne
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_23
    all_goals rd_ne
  · intro h; exact absurd rfl h
  · rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne]
    · exact hinv_26
    all_goals rd_ne
  · intro _
    right
    unfold Apart at hSR
    simp only [Layouts.OptionE.byteSize] at hSR
    have hR8 : (m.getMem (regs .x11 + 24#64) + 8#64).toNat = (m.getMem (regs .x11 + 24#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    exact hErr (by rw [hc]; decide)

set_option hygiene false in
/-- A saved register's slot of the frame is kept by `next_scalar`, which writes its result's slot, the sponge and the
    stream offset. -/
local macro "slot_keep" : tactic => `(tactic| (
  rw [keep1_1 _ (BitVec.le_def.2 (by simp only [hsp, h8, h16, h24]; omega)) (by
    simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp,
      Layouts.ResultE.byteSize, Layouts.Sponge.byteSize, not_or]
    refine ⟨by simp only [h8, h16, h24]; omega, by simp only [h8, h16, h24]; omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    simp only [h8, h16, h24, h336] at this
    omega)]))

set_option rv_sym.heap true in
/-- From `next_scalar`'s call to the return. -/
theorem midE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 48 + needN ≤ need) (hns : NextScalarEB.specE env p L.nextScalar.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) ScalarsIter.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSR : Apart (regs .x10) Layouts.OptionE.byteSize (m.getMem (regs .x11 + 24#64)) 16) :
    ∀ R M, ScalarsIterB.MidInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hT := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rv_introT hinv
  have hoA := hC.oA
  have hns' : HoldsT env p L.nextScalar.idx needN
      (fun regs m => NextScalarT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64)
      (fun regs m r' m' => (NextScalarT.PostT env regs m r' m' ∧ m'.getMem (regs .x11) = 0#64) ∧
        NextErrB.ErrTwo regs m')
      (NextScalar.Out Layouts.ResultE.byteSize) := hns
  rv_symT hp stop [32] with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)] using [hns']
  refine tailE env p i L hp hk hstk (by omega) hnx hal hW hC hSR _ _ ?_
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  iterate 13 · rv_closeT
  all_goals
    have hsp : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hx := hO.1.1
    have hx2 := hO.1.2
    have := env.layout
    have := hinv_16.2.1
    simp only [Layouts.Transcript.byteSize] at hx hx2
    have h336 : (m.getMem (regs .x11) + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat =
        (m.getMem (regs .x11)).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  · refine Env.Frame.trans hinv_16 hret1_14 (by omega) fun b hb => ?_
    simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp,
      Layouts.ResultE.byteSize] at hb
    rcases hb with hb | hb | hb
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))
  · rw [hret1_32, hinv_17]
  · exact hret1_15
  · slot_keep; exact hinv_19
  · slot_keep; exact hinv_20
  · slot_keep; exact hinv_21
  · exact ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · have hlA := hC.wA.lt
    have hap := hC.apAT
    unfold Apart at hap
    simp only [Layouts.Transcript.byteSize] at hap
    have h8a : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hk2 : (regs .x11 + 8#64).toNat < (env.next M).toNat ∨
        (top + 18446744073709551568#64).toNat ≤ (regs .x11 + 8#64).toNat := by
      have := hinv_16.1
      rw [h8a, hsp]
      rcases hoA.1 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hoA1 := hoA.1
    rw [keep1_2 _ hk2 (by
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp, h8a,
        Layouts.ResultE.byteSize, Layouts.Sponge.byteSize, not_or]
      refine ⟨by omega, by omega, fun h => ?_⟩
      have := congrArg BitVec.toNat h
      rw [h8a, h336] at this
      omega)]
    exact hinv_35
  · exact hinv_36
  · exact hret1_30
  · rw [show top + 18446744073709551576#64 = top + 18446744073709551568#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact hret1_31

/-- `ScalarsIterB.NoneInvB`, and the range exhausted at entry. -/
def NoneInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ScalarsIterB.NoneInvB env ret top regs m R M ∧
    (m.getMem (regs .x11 + 16#64)).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat

set_option rv_sym.heap true in
/-- On an exhausted range: `None` stored into the slot. -/
theorem none_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) ScalarsIter.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnN : 48 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, NoneInvE env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨hinv, hcmp⟩ := hinv
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlS := hwS.lt
  rv_symT hp with [(by omega : env.stackLimit.toNat + 48 ≤ top.toNat)]
  all_goals
    have hlT := hC.tT.2.1.lt
    have hap := hC.apST
    unfold Apart at hap
    simp only [Layouts.OptionE.byteSize, Layouts.Transcript.byteSize] at hap hlS hlT
  · exact Tactic.frame_out hinv_13 (by simpa using out_slot (m := m) (k := 0) (by omega) hlS)
      (hwS.ne_next (Nat.le_refl _) (by simp only [Layouts.OptionE.byteSize]; omega))
  · rw [MachineState.getMem_setMem_ne]
    · exact hinv_21
    rd_ne
  · rw [MachineState.getMem_setMem_ne]
    · exact hinv_22
    rd_ne
  · intro h; exact absurd rfl h
  · rw [MachineState.getMem_setMem_ne]
    · exact hinv_23
    rd_ne
  · exact fun _ => Or.inl hcmp

set_option rv_sym.heap true in
/-- **The iterator returns `PostKE`.** -/
theorem keptE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 48 + needN ≤ need) (hns : NextScalarEB.specE env p L.nextScalar.idx needN) :
    HoldsT env p i need (fun regs m => (PreT env regs m ∧ m.getMem (m.getMem (regs .x11)) = 0#64) ∧
      Apart (regs .x10) Layouts.OptionE.byteSize (m.getMem (regs .x11 + 24#64)) 16) (PostKE env)
      ScalarsIter.Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
    ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24, hpre_25,
    hpre_26, ⟨hpre_27, hpre_28⟩, hpre_29, hpre_30, hpre_31, hpre_32, hpre_33, ⟨hpre_34, hpre_35⟩, hpre_36, hpre_37,
    hpre_38⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38
  have hwA := hC.wA
  have haA := hC.aA
  have hoA := hC.oA
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [28, 50] with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)]
  · refine none_okE env p i L hp hk hpre_3 (by omega) hpre_5 hpre_41 hpre_42 hC _ _ ?_
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?cmp⟩
    case cmp => exact BitVec.le_def.mp hc
    iterate 15 · rv_closeT
    · exact slots3.1
    · exact slots3.2.1
    · exact slots3.2.2
    · refine (hC.tT.frameF hC.tO ?_ hpre_5 (by omega)).1.1
      rv_closeT
    · simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 48)]
      exact hpre_39
  · refine midE env p i L hp hL hnN hns hk hpre_3 hpre_5 hpre_41 hpre_42 hC hpre_40 _ _ ?_
    have hlT := hC.tT.2.1.lt
    have hlP := hC.tT.2.2.2.2.1.lt
    have hlA := hC.wA.lt
    have hF : ∀ M, env.Frame top Tactic.F m M → env.Frame top (fun b => b = regs .x11 + 8#64) m
        (M.setMem (regs .x11 + 8#64) (m.getMem (regs .x11 + 8#64) + 1#64)) := fun M h =>
      Tactic.frame_out (Env.Frame.trans (Env.Frame.refl hpre_5) h (Nat.le_refl _) fun _ h => h.elim) rfl
        (hwA.ne_next_add (o := 8) (by decide))
    have hout : ∀ k, (k = 0 ∨ k = 320 ∨ k = 328) →
        ¬ (m.getMem (regs .x11) + BitVec.ofNat 64 k = regs .x11 + 8#64) := fun k hk =>
      apart_ne hC.apAT hlA hlT (by decide) (by simp only [Layouts.Transcript.byteSize]; omega)
    have hq : ∀ k, (k = 8 ∨ k = 16) →
        ¬ (m.getMem (m.getMem (regs .x11) + 328#64) + BitVec.ofNat 64 k = regs .x11 + 8#64) := fun k hk =>
      apart_ne hC.apAP hlA hlP (by decide) (by simp only [Layouts.Proof.byteSize]; omega)
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    iterate 15 · rv_closeT
    · refine Tactic.frame_out ?_ (Or.inr (Or.inl rfl)) (hwA.ne_next_add (o := 8) (by decide))
      rv_closeT
    · rv_closeT
    · rv_closeT
    · rewrite [MachineState.getMem_setMem_ne (ne_owned hC.oA hpre_5 (by omega) (by omega) (by decide))]
      exact slots3.1
    · rewrite [MachineState.getMem_setMem_ne (ne_owned hC.oA hpre_5 (by omega) (by omega) (by decide))]
      exact slots3.2.1
    · rewrite [MachineState.getMem_setMem_ne (ne_owned hC.oA hpre_5 (by omega) (by omega) (by decide))]
      exact slots3.2.2
    · refine (hC.tT.frame hC.tO (hF _ ?_) hpre_5 (by omega) hout hq).1
      rv_closeT
    · refine (hC.tT.frame hC.tO (hF _ ?_) hpre_5 (by omega) hout hq).2.1
      rv_closeT
    · exact MachineState.getMem_setMem_eq
    · exact BitVec.lt_def.mp hc
    · have h0 := hout 0 (by omega)
      simp only [BitVec.add_zero] at h0
      rw [MachineState.getMem_setMem_ne h0]
      simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 48)]
      exact hpre_39

/-- **`next_scalars`' iterator never aborts and returns `IterEnd`**, from `keptE` and `ScalarsIter.Out`'s
    frame (`TranscriptAtT.frameS`). -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 48 + needN ≤ need) (hns : NextScalarEB.specE env p L.nextScalar.idx needN) :
    specE env p i need :=
  Isa.TContract.mono (keptE env p i L hp hL hnN hns) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨⟨hP, _⟩, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hA⟩, hg, hE⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hA⟩, hg⟩, hE⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **The iterator with its exit from `PreE` and the stream `Placed`**: `totalE`, its precondition strengthened. -/
theorem totalPE {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specE env p i need) :
    HoldsT env p i need (fun regs m => PreE env regs m ∧ StreamPlaced env m (m.getMem (regs .x11))) (PostE env)
      ScalarsIter.Out :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.ScalarsIterEB

/-- info: 'Rv64mc.Proof.Transcript.ScalarsIterEB.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.ScalarsIterEB.totalE
