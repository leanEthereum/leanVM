/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyPE.Ns

  `sumcheck_round_poly`'s two calls of `next_scalars` with the error's payload: `SumcheckRoundPolyW`'s `a_nsW` (the
  `Some` arm, instruction 28) and `b_nsW` (the `None` arm, instruction 79) re-run over `NsFE`, so that the `Err`
  return (instruction 132) gets the payload `s5` (the slot's word after the tag) not the `Ok` niche.

  ## Main results

  * `a_nsWE`, `b_nsWE`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyPE.Ret

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs HdrV HRegs base_call hdrV_of_vecT)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- `SumcheckRoundPolyW.a_nsW` with `next_scalars`' error carried to the `Err` return. -/
theorem a_nsWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need)
    (hns : NsFE env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim e : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim (some e) regs = none → ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧
      R .x21 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      (∃ tail t2, R0 t claim (some e) regs = fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail)
        t2 ∧ TranscriptAt env M (regs .x11) t2 ∧ TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      R .x12 = regs .x12 + 18446744073709551615#64 ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hSR, h12, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultVecE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  clear hT
  have hY : True → _ := fun _ => h12
  clear h12
  rv_introT hR
  rv_introT hSR
  rv_symT hp stop [68, 264] with [hL, hlim] using [nsWE hns t]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨hT, hSA⟩ := hX trivial
    rw [nsS]
    simp only [NextScalars.Pre, NextScalar.SlotArgs, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hSA ⊢
    exact ⟨hT, hSA⟩
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_33 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hq := hret1_31
    have hpq := hret1_32
    rw [nsQ] at hq
    simp only [NextScalars.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero,
      Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, StateT.run] at hq
    rw [hY trivial, sub1_word] at hq
  · cases hr : Model.TM.nextScalars (Model.usizeSub (regs .x12).toNat 1) t with
    | none =>
      have hr' : Model.TM.nextScalars (R .x12).toNat t = none := by rw [hY trivial, sub1_word]; exact hr
      have hpay := nsP_none hpq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hr')
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        at hpay
      exact herr (run_some_none hr) _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hpay, hB1⟩
    | some r =>
      rw [hr] at hq
      have := (tail_of hq.1).2
      rw [hc] at this
      exact absurd this (by decide)
  · cases hr : Model.TM.nextScalars (Model.usizeSub (regs .x12).toNat 1) t with
    | none =>
      rw [hr] at hq
      exact absurd hq hc
    | some r =>
      rw [hr] at hq
      exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, hB1⟩,
        ⟨hSR_1, hSR_2, hSR_3, hSR_4, hSR_5, hSR_6⟩, r.1, r.2, run_some_some hr, hq.2, (tail_of hq.1).1⟩

set_option rv_sym.heap true in
/-- `SumcheckRoundPolyW.b_nsW` with `next_scalars`' error carried to the `Err` return. -/
theorem b_nsWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need)
    (hns : NsFE env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim none regs = none → ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧
      R .x21 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k tail t2, R0 t claim none regs = fin (bitsOf (regs .x12).toNat 0) ([k, claim + Model.sumRust tail] ++ tail)
        t2 ∧ R .x24 = (Model.limbs k).1 ∧ R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t2 ∧
        TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k t1, Model.TM.nextScalar.run t = some (k, t1) ∧ R .x24 = (Model.limbs k).1 ∧
        R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hNR, k, t1, h1, h24, h23, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultVecE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  have hY : True → _ := fun _ => And.intro h1 (And.intro h24 (And.intro h23 hNR))
  clear hT h1 h24 h23
  rv_introT hR
  rv_symT hp stop [178, 264] with [hL, hlim] using [nsWE hns t1]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨hT, hSA⟩ := hX trivial
    rw [nsS]
    simp only [NextScalars.Pre, NextScalar.SlotArgs, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hSA ⊢
    exact ⟨hT, hSA⟩
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_33 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    obtain ⟨h1, h24, h23, hNR⟩ := hY trivial
    have hq := hret1_31
    have hpq := hret1_32
  · cases hr : Model.TM.nextScalars (R .x20 + 18446744073709551614#64).toNat t1 with
    | none =>
      have hpay := nsP_none hpq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hr)
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        at hpay
      exact herr (ns2_none h1 (by rw [← hNR.2.2.1]; exact hr)) _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hpay, hB1⟩
    | some r =>
      have := (tail_of (nsQ_some hq hr).1).2
      rw [hc, show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
      omega
  · cases hr : Model.TM.nextScalars (R .x20 + 18446744073709551614#64).toNat t1 with
    | none =>
      exact absurd (nsQ_none hq hr) hc
    | some r =>
      have hq := nsQ_some hq hr
      exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, hB1⟩, hNR, k, r.1, r.2,
        ns2_some h1 (by rw [← hNR.2.2.1]; exact hr), h24, h23, hq.2, (tail_of hq.1).1⟩

end Rv64mc.Proof.Transcript.SumcheckRoundPolyPE
