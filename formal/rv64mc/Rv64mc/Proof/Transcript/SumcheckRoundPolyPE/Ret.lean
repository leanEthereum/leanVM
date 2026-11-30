/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyPE.Ret

  The returns of `sumcheck_round_poly`'s functional proof with the error's payload (`PostKWE`: `PostKW` and
  `ErrPay.NotOk` at the slot). The three `Err` returns store the slot's tag `-1` and a payload that is not
  `Result<(), VerifierError>`'s `Ok` niche: `next_scalar`'s error (instructions 74 to 77, `err74WE`), `grind_check`'s
  result, not `-1` by the branch at 127 (instructions 128 to 130, `err128WE`), `next_scalars`' error (instructions
  132 to 134, `err132WE`). The `Ok` return (`ok136WE`) is `SumcheckRoundPolyW.ok136W`: its slot's first word is a
  capacity, below `2 ^ 63`. Also here: `next_scalars`' functional contract with the error's payload (`NsFE`), the
  join's `grind_check` part carrying its error (`join_cWE`) and `next_scalar`'s part carrying its error (`b_n1WE`).

  ## Main definitions

  * `NsFE`, `NsP`, `PostKWE`

  ## Main results

  * `nsFE_of`, `nsWE`, `nsP_none`, `notOk_some`, `notOk_st`, `err132WE`, `err74WE`, `err128WE`, `ok136WE`,
    `join_cWE`, `b_n1WE`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW
import Rv64mc.Proof.Transcript.NextScalarsPE
import Rv64mc.Spec.Runtime.ErrPay

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs HdrV hdrV_sp base_call keep_none
  frame_not_out)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-! ## `next_scalars` with the error's payload -/

/-- `next_scalars`' functional total contract with the error's payload: `NsF` with `NextScalarsPE.PostE`. -/
def NsFE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => NextScalarsT.PreT env regs m ∧ NextScalars.Pre env t regs m)
    (fun regs m r' m' => NextScalarsT.PostT env regs m r' m' ∧ NextScalarsPE.PostE env t regs m r' m')
    (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop)

theorem nsFE_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : NextScalarsT.specT env p i need)
    (hp : NextScalarsPE.specE env p i need) : NsFE env p i need := fun t => ht.of_holds (hp t)

/-- `NextScalarsPE.PostE`'s payload half, sealed for the executor. -/
@[irreducible] def NsP (t : Model.TState) (regs : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.TM.nextScalars (regs .x12).toNat).run t with
  | none => m'.getMem (regs .x10 + 8#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag
  | some _ => True

theorem nsP_none {t : Model.TState} {r : Reg → Word} {m1 : MachineState} (hq : NsP t r m1)
    (hr : Model.TM.nextScalars (r .x12).toNat t = none) :
    m1.getMem (r .x10 + 8#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag := by
  rw [NsP, StateT.run, hr] at hq
  exact hq

theorem nsWE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : NsFE env p i need) (t : Model.TState) :
    HoldsT env p i need (fun regs m => NextScalarsT.PreT env regs m ∧ NsS env t regs m)
      (fun regs m r' m' => NextScalarsT.PostT env regs m r' m' ∧ NsQ env t regs m r' m' ∧ NsP t regs m')
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  unfold NsS NsQ NsP; exact h t

/-! ## The returns -/

/-- What the run gives with the error's payload: `PostKW` and the slot's payload not the `Ok` niche. -/
def PostKWE (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostKW env t claim eq regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- Where the run succeeds, the slot's first word is a capacity, not the niche. -/
theorem notOk_some {env : Env} {t t3 : Model.TState} {claim : E} {eq : Option E} {poly : List E}
    {regs r' : Reg → Word} {m m' : MachineState} (hrun : R0 t claim eq regs = some (poly, t3))
    (h : PostS env t claim eq regs m r' m') : ErrPay.NotOk m' (regs .x10) := by
  dsimp only [R0] at hrun
  rw [postS, SumcheckRoundPoly.Post, hrun] at h
  obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := h
  intro h0
  have hc := hv.cap_eq
  have hl := hv.cap_lt
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero, h0] at hc
  have e : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
  rw [← hc, show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at e
  omega

/-- The three stores of an `Err` return: the payload at `a + 8`. -/
theorem notOk_st {M : MachineState} {a v0 v1 v2 : Word} (ha : a.toNat + 24 < 2 ^ 64)
    (h1 : v1 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag) :
    ErrPay.NotOk (((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2) a := fun _ => by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)), MachineState.getMem_setMem_eq]
  exact h1

set_option hygiene false in
/-- The goals left by a return after `Err` stored into the slot: `SumcheckRoundPolyW`'s `err_closeW`, and the
    payload by `notOk_st`. -/
local macro "err_closeWE" : tactic => `(tactic| (
  have hlS := hwS.lt
  have hlT := hC.tT.2.1.lt
  have o : ∀ k : Nat, k < 24 → NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
    fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by
      simp only [Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega⟩
  have n : ∀ k : Nat, k < 24 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
  have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
    Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
  have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  first
  | exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  | exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.1
  | exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.2
  | exact fun h => absurd h10 h
  | exact fun h => absurd rfl h
  | exact err_post hrun h10 (by omega)
  | exact err_post hrun rfl (by omega)
  | exact notOk_st (by omega) hpay))

set_option rv_sym.heap true in
/-- `Err` into the slot from `next_scalars`' result (instruction 132), its payload `s5`, the return. -/
theorem err132WE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧
      R .x21 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hpay, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeWE

set_option rv_sym.heap true in
/-- `Err` into the slot from `next_scalar`'s result (instruction 74), its payload `s8`, the return. -/
theorem err74WE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ R .x24 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hpay, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeWE

set_option rv_sym.heap true in
/-- `Err` into the slot from `grind_check`'s result (instruction 128), its payload `a0`, the return. -/
theorem err128WE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧
      R .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hpay, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeWE

/-- `Ok` of the vector at `sp` into the slot (instruction 136), the return: `ok136W`, the slot's first word a
    capacity. -/
theorem ok136WE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧ VecT env M (top + 18446744073709551440#64) 16) ∧
      (∃ poly t3, R0 t claim eq regs = some (poly, t3) ∧ TranscriptAt env M (regs .x11) t3 ∧
        PolyAt env m M top poly) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h
  obtain ⟨-, poly, t3, hrun, -⟩ := id h
  exact ok136W env p i L hp (fun r' m' ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
    hk r' m' ⟨⟨ha, hf, hst, hP, notOk_some hrun hP.2⟩, hc⟩) hstk hn hal hW hC hS h2 R M h

/-! ## The parts that reach an `Err` return -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- `SumcheckRoundPolyW.join_cW` with `grind_check`'s result, not `-1`, carried to the `Err` return. -/
theorem join_cWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 176 + needG ≤ need)
    (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eq : Option E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim eq regs = none → ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧
      R .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧
      (∃ poly t3, R0 t claim eq regs = some (poly, t3) ∧ TranscriptAt env M (regs .x11) t3 ∧
        PolyAt env m M top poly) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧ JW env t claim eq regs m top ((R .x10 >>> 32).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, poly, t2, hrun, hT, hP⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.1.1; rw [h2] at this; exact this
  have hX : True → _ := fun _ => And.intro hrun (And.intro hT (And.intro hP (And.intro hV
    (And.intro (slot_tr hB hS h2 hlim) hta))))
  clear hrun hT hP hta
  rv_introT hR
  have hY := PLift.up hV
  clear hV
  rv_symT hp stop [256, 272] with [hL, hlim] using [gcW hgc t2]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨-, hT, -, -, ⟨hF, hPS⟩, -⟩ := hX trivial
    rw [gcS]
    simp only [GrindCheck.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine ⟨hT, hF, hPS, ?_⟩
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (R .x10).isLt
    omega
  all_goals
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact Or.inr ha) keep1_1 hT1.1
    have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    have hV1 := Layout.FormReprT.vecT_keep hY.down hret1_14.1 fun b h1 h2 =>
      rd1 b (by omega) (frame_not_out hB hlim (by omega) (by omega))
    have hq := hret1_30
    rw [gcQ] at hq
    simp only [GrindCheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.ResultUnit.Ok.tag] at hq
    obtain ⟨hrun, -, hP, hV0, ⟨hF, -⟩, hta⟩ := hX trivial
    have hP1 := polyAt_call hP hV0 hret1_14 hB.1.1.2.1 hlim fun b hb => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Sponge.byteSize] at hb
      have := hF.1
      have := hB.1.1.2.1
      have hlay := env.layout
      rcases hb with hb | hb
      · omega
      · have h2' := hF.2
        simp only [Layouts.Transcript.byteSize] at h2'
        rw [hb, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
        simp only [Layouts.Transcript.stream_offset]
        omega
    unfold fin at hrun
    simp only [StateT.run] at hq hrun
    clear hY
  · cases hg : Model.TM.grindCheck (R .x10 >>> 32).toNat t2 with
    | none => rw [hg] at hq; exact absurd hc hq
    | some r =>
      rw [hg] at hq hrun
      exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1, hV1⟩, poly, r.2, hrun, hq.2, hP1⟩
  · cases hg : Model.TM.grindCheck (R .x10 >>> 32).toNat t2 with
    | none =>
      rw [hg] at hrun
      exact herr hrun _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hc, hB1⟩
    | some r => rw [hg] at hq; exact absurd hq.1 hc

set_option rv_sym.heap true in
/-- `SumcheckRoundPolyW.b_n1W` with `next_scalar`'s error carried to the `Err` return. -/
theorem b_n1WE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 176 + needS ≤ need)
    (hn1 : N1F env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim none regs = none → ∀ R M, BRegs top regs R ∧
      R .x24 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k t1, Model.TM.nextScalar.run t = some (k, t1) ∧ R .x24 = (Model.limbs k).1 ∧
        R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hNR, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  clear hT
  rv_introT hR
  rv_symT hp stop [148, 158] with [hL, hlim] using [n1W hn1 t]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨hT, hSA⟩ := hX trivial
    rw [n1S]
    simp only [NextScalar.Pre, NextScalar.SlotArgs, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hSA ⊢
    exact ⟨hT, hSA⟩
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hq := hret1_30
    rw [n1Q] at hq
    simp only [NextScalar.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, StateT.run] at hq
  · cases hr : Model.TM.nextScalar t with
    | none =>
      rw [hr] at hq
      exact absurd (res_none hq) (by rw [hc]; decide)
    | some r =>
      rw [hr] at hq
      obtain ⟨h0, h1, h3⟩ := res_some hq.1
      exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, hNR, r.1, r.2, hr, h1, h3, hq.2⟩
  · cases hr : Model.TM.nextScalar t with
    | none =>
      rw [hr] at hq
      have hpay := hq.2
      simp only [Layouts.ResultE.Err.f0, BitVec.add_assoc, BitVec.reduceAdd] at hpay
      exact herr (run_none_none hr) _ _ ⟨⟨rfl, rfl, rfl⟩, hpay, hB1⟩
    | some r =>
      rw [hr] at hq
      exact absurd (res_some hq.1).1 hc

end Rv64mc.Proof.Transcript.SumcheckRoundPolyPE
