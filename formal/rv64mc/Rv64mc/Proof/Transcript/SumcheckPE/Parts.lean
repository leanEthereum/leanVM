/-
  Rv64mc.Proof.Transcript.SumcheckPE.Parts

  `sumcheck`'s parts with the error's payload (`PostKWE`: `SumcheckW.PostKW` and `ErrPay.NotOk` at the result). The
  round polynomial (`rp_okWE`, `SumcheckW.rp_okW` re-run over `SumcheckRoundPolyPE.FnE`): where its slot's tag is
  `-1` (the branch at 65), its payload (`s6`, the slot's word after the tag) is not the `Ok` niche. The `Err` return
  (`err_okWE`, instructions 92 to 96) stores it after the tag. The `Ok` return (`fin_okWE`) is `SumcheckW.fin_okW`:
  the result's first word is the point's capacity, below `2 ^ 63`.

  ## Main definitions

  * `RpP`, `PostKWE`

  ## Main results

  * `rpWE`, `notOk_some`, `rp_okWE`, `err_okWE`, `fin_okWE`
-/

import Rv64mc.Proof.Transcript.SumcheckW
import Rv64mc.Proof.Transcript.SumcheckRoundPolyPE

namespace Rv64mc.Proof.Transcript.SumcheckPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckT (Out Ctx BaseM LInv PInv FInv LRegs base_call hdrV_at eq_elem apart24)
open Rv64mc.Proof.Transcript.SumcheckW
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rf_simp" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-! ## `sumcheck_round_poly` with the error's payload -/

/-- `ErrPay.NotOk` at the slot, sealed for the executor. -/
@[irreducible] def RpP (regs : Reg → Word) (m' : MachineState) : Prop := ErrPay.NotOk m' (regs .x10)

theorem rpP {regs : Reg → Word} {m' : MachineState} : RpP regs m' ↔ ErrPay.NotOk m' (regs .x10) := by
  unfold RpP; rfl

theorem rpWE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumcheckRoundPolyPE.FnE env p i need)
    (t : Model.TState) (claim : E) (eq : Option E) :
    HoldsT env p i need
      (fun regs m => SumcheckRoundPolyT.PreT env regs m ∧ SumcheckRoundPolyW.PreSS env t claim eq regs m)
      (fun regs m r' m' => SumcheckRoundPolyT.PostT env regs m r' m' ∧ RpQ env t claim eq regs m r' m' ∧
        RpP regs m')
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  unfold SumcheckRoundPolyW.PreSS RpQ RpP
  exact Isa.TContract.mono (h t claim eq) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, ⟨hT, hQ⟩, hN⟩, hc⟩ => ⟨⟨ha, hf, hst, hT, hQ, hN⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-! ## The returns -/

/-- What the run gives with the error's payload: `SumcheckW.PostKW` and the result's payload not the `Ok` niche. -/
def PostKWE (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostKW env t claim eqs regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- Where the run succeeds, the result's first word is the point's capacity, not the niche. -/
theorem notOk_some {env : Env} {t tn : Model.TState} {claim cl : E} {eqs : List (Option E)} {pts : List E}
    {regs r' : Reg → Word} {m m' : MachineState} (hrun : Run0 t claim eqs regs = some ((pts, cl), tn))
    (h : PostS env t claim eqs regs m r' m') : ErrPay.NotOk m' (regs .x10) := by
  dsimp only [Run0] at hrun
  rw [postS, Sumcheck.Post, hrun] at h
  obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := h
  intro h0
  have hc := hv.cap_eq
  have hl := hv.cap_lt
  simp only [vecCap, Layouts.Vec.cap, Layouts.VecEE.f0, BitVec.add_zero, h0] at hc
  have e : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
  rw [← hc, show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at e
  omega

set_option rv_sym.heap true in
/-- `SumcheckW.err_okW` with the payload `s6` stored after the tag. -/
theorem err_okWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eqs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ R .x22 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧
      BaseM env ret top regs m M) ∧ Run0 t claim eqs regs = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hpay, hB⟩, hrun⟩
  have hX : True → ∀ r' v1 v2, PostS env t claim eqs regs m r'
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) :=
    fun _ _ _ _ => err_post hrun (by have := hC.wS.lt; omega)
  clear hrun
  have hM := hB.1
  have hsT := hB.2.1.1
  have h0 := hB.2.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    rw [h0]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 40 → Out regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hS := NextScalarsT.sret_spongeT (v0 := 18446744073709551615#64) (v1 := R .x22) (v2 := R .x21)
      (hwS.sub (Nat.le_refl _) (by omega)) hsT (apart24 hC.apST) hlT
  all_goals first
    | exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
        (o 16 (by omega)) (n 16 (by omega))
    | exact hS.2.2.1
    | exact hS.2.2.2
    | exact fun h => absurd MachineState.getMem_setMem_eq h
    | exact hX trivial _ _ _
    | exact fun _ => by rw [MachineState.getMem_setMem_eq]; exact hpay

/-- `SumcheckW.fin_okW`, the result's first word a capacity. -/
theorem fin_okWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hk : ∀ r' m', HoldsT.post env (PostKWE env t claim eqs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h
  obtain ⟨-, pts, cl, tn, hrun, -⟩ := id h
  exact fin_okW env p i L hp (fun r' m' ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
    hk r' m' ⟨⟨ha, hf, hst, hP, notOk_some hrun hP.2⟩, hc⟩) hstk hn hal hW hC hS h2 R M h

/-! ## The round polynomial -/

set_option rv_sym.heap true in
/-- `SumcheckW.rp_okW` over `SumcheckRoundPolyPE.FnE`, the slot's payload carried to the `Err` return. -/
theorem rp_okWE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need)
    (hrp : SumcheckRoundPolyPE.FnE env p L.sumcheckRoundPoly.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hw : inWindow (regs .x15) (24 * (regs .x16).toNat) = true) (ha : (regs .x15).toNat % 8 = 0)
    (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top) {j : Nat}
    (herr : ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ R .x22 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧
      BaseM env ret top regs m M) ∧ Run0 t claim eqs regs = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, PInv env ret top regs m j R M ∧ PW env t claim eqs regs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m j R M ∧ LW env t claim eqs regs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, h18', pts, cl, tj, hrun, hlen, h22, h21, hT, hpf, hE⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨he1, he2⟩ := eq_elem hw ha hj
  have hjl : j < eqs.length := n_eq hS ▸ hj
  have hlim0 : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hrpW := rpWE hrp tj cl eqs[j]
  have hY : True → _ := fun _ => And.intro (rp_pre (cl := cl) hS h2 hlim0 hB hT hjl)
    (And.intro hrun (And.intro hlen (And.intro hpf (And.intro hE hK))))
  clear hrun hlen hpf hE hT
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 hK))))
  clear h8 h10 h18 hK
  rv_symT hp stop [184, 132] with [hL, hlim] using [hrpW]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -, -⟩ := hB
                 assumption)
  · refine (hY trivial).1 _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] <;> assumption
  all_goals
    obtain ⟨hB, h8, h10, h18, hK⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 (by assumption) hret1_15
      (fun a ha => rp_out (by rf_simp) (by rf_simp) (by omega) ha)
      keep1_1 hT1.1
    have hq := hret1_31
    have hpq := hret1_32
    rw [rpQ] at hq
    rw [rpP] at hpq
    simp only [SumcheckRoundPoly.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero,
      Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag] at hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hpq
    rw [h18'] at hq
    obtain ⟨hPre, hrun, hlen, hpf, hE, hK'⟩ := hY trivial
  · have hpay := hpq hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpay
    cases hr : (Model.TM.sumcheckRoundPoly (regs .x14).toNat cl eqs[j]).run tj with
    | none => exact herr _ _ ⟨⟨rfl, hpay, hB1⟩, by rw [hrun, rest_err hjl hr]⟩
    | some r =>
      rw [hr] at hq
      have := (poly_of hq.1).2.2.2
      rw [hc] at this
      exact absurd this (by decide)
  · cases hr : (Model.TM.sumcheckRoundPoly (regs .x14).toNat cl eqs[j]).run tj with
    | none =>
      rw [hr] at hq
      exact absurd hq hc
    | some r =>
      obtain ⟨poly, t1⟩ := r
      rw [hr] at hq
      obtain ⟨hPe, hPl, hPf, -⟩ := poly_of hq.1
      have hv := hdrV_at 18446744073709551488#64 (hret1_30 hc)
      simp only [BitVec.reduceAdd] at hv
      have hn1 := hret1_14.1
      refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
        (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18, ?_⟩, _, hv.1.mono (Nat.le_refl _),
        hv.2.2⟩, h18', pts, poly, t1, hrun.trans (rest_step hjl hr), hlen, hq.2, (rp_proof hr).trans hpf,
        elist_call hret1_14 (fun a ha => out_lim hS h2 hlim (rp_out (by rf_simp) (by rf_simp) (by omega) ha)) hE
          (Or.inr ?_), hPe, hPl, ?_⟩
      · exact ⟨hK.1, le_trans hK.2.1 hret1_14.1, hK.2.2⟩
      · simp only [List.length_map, hlen, Tactic.rf]
        have := hK.2.1
        omega
      · simp only [Tactic.rf]
        rcases hPf with h0 | ⟨hf1, hf2⟩
        · exact .inl h0
        · exact .inr ⟨by have := hK.2.1; omega, hf2⟩

end Rv64mc.Proof.Transcript.SumcheckPE
