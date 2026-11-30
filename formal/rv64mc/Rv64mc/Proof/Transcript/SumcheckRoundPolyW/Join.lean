/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Join

  The join of `sumcheck_round_poly`'s functional proof after `concat` (instruction 234): `SumcheckRoundPolyT`'s
  `join_b` (`grinding_bits`) and `join_c` (`grind_check`, then the branch on its result) re-run with the round
  polynomial at `sp` (`PolyAt`), the transcript at the state after the coefficients (`t2`) and the mirror's run
  reduced to `grind_check`'s (`fin`). `grind_check`'s functional contract gives the transcript's next state where the
  run succeeds, and decides which return is taken.

  ## Main results

  * `tr_call`, `join_bW`, `join_cW`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Ret

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs HdrV hdrV_sp base_call keep_none frame_not_out)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The transcript across a call from `sp`** whose `out` lies in the frame below `top`: the transcript and its
    proof as the entry's `SlotArgs` place them. -/
theorem tr_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out : Word → Prop}
    {t : Model.TState} (hB : BaseM env ret top regs m M) (hT : TranscriptAt env M (regs .x11) t)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hf : env.Frame (top + 18446744073709551440#64) out M X)
    (hout : ∀ b, out b → top.toNat - 176 ≤ b.toNat ∧ b.toNat < top.toNat) : TranscriptAt env X (regs .x11) t := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  obtain ⟨hTf, -, hq, -, -⟩ := hS
  rw [h2] at hTf hq
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2
  have hnx := hB.1.1.2.1
  refine hT.frameS hf hnx (by omega) (by omega) hTf hq hpa hB.1.1.1 fun b hb => ?_
  have h1 := hout b hb
  have h3 := hTf.1
  refine ⟨by omega, fun h => by unfold InRange at h; omega, fun h => ?_⟩
  unfold InRange at h
  rw [hpa] at h
  rcases hq with hq | hq
  · unfold Env.Live at hq; have := hB.1.1.1; omega
  · omega

/-- The join's state with values: the polynomial at `sp`, the transcript at `t2`, the run reduced to `grind_check`
    of `b` bits. -/
def JW (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState) (top : Word)
    (b : Nat) (M : MachineState) : Prop :=
  ∃ poly t2, R0 t claim eq regs = fin b poly t2 ∧ TranscriptAt env M (regs .x11) t2 ∧ PolyAt env m M top poly

set_option rv_sym.heap true in
/-- `grinding_bits` (instructions 117 to 121), to `grind_check`'s arguments (122), with values. -/
theorem join_bW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 176 + needB ≤ need)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eq : Option E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧ JW env t claim eq regs m top ((R .x10 >>> 32).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧
      JW env t claim eq regs m top (Model.grindingBitsRust (BitVec.ofNat 128 (R .x20 + R .x25).toNat)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, poly, t2, hrun, hT, hP⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hX : True → _ := fun _ => And.intro hrun (And.intro hT (And.intro hP (And.intro hB hV)))
  clear hrun hT hP
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hY := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [244] with [hL, hlim] using [hgb]
  obtain ⟨hV, hB⟩ := hY.down
  obtain ⟨hrun, hT, hP, hB0, hV0⟩ := hX trivial
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl⟩, keep_none hB hV hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2⟩, poly, t2,
    ?_, tr_call hB0 hT hS h2 hlim hret1_14 fun _ h => h.elim,
    polyAt_call hP hV0 hret1_14 hnM hlim fun _ h => h.elim⟩
  rw [hrun]
  exact congrArg (fun b => fin b poly t2) (bits_word (R .x20 + R .x25)).symm

/-- The transcript as a callee from `sp` sees it: in a caller's frame, its proof safe. -/
theorem slot_tr {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m)
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) :
    InFrame (top + 18446744073709551440#64) (regs .x11) Layouts.Transcript.byteSize ∧
      ProofSafe env M (top + 18446744073709551440#64) (regs .x11) := by
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  obtain ⟨hTf, -, hq, -, -⟩ := hS
  rw [h2] at hTf hq
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2
  refine ⟨⟨by have := hTf.1; omega, hTf.2⟩, ?_⟩
  unfold ProofSafe at hq ⊢
  rw [hpa]
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; have := hB.1.1.1; omega)
  · exact .inr (by omega)

set_option rv_sym.heap true in
/-- `grind_check` (instructions 122 to 125), then the branch on its result: `Err` (instruction 128) where the run
    fails, `Ok` (136) with the transcript at its next state where it succeeds. -/
theorem join_cW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 176 + needG ≤ need)
    (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eq : Option E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim eq regs = none → ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩)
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
      exact herr hrun _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩
    | some r => rw [hg] at hq; exact absurd hq.1 hc

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
