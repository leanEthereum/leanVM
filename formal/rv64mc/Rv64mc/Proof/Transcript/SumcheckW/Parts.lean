/-
  Rv64mc.Proof.Transcript.SumcheckW.Parts

  `sumcheck`'s functional parts over the loop's round: `SumcheckT`'s `rp_ok` and `smp_ok` re-run with values. The
  round polynomial (`rp_okW`): `sumcheck_round_poly` at the round's transcript state, claim and equality factor
  (`rp_pre`) gives the polynomial and the transcript's next state, or the run fails and the result gets `Err`. The
  sample (`smp_okW`): the challenge is the sponge's, the transcript's sponge sampled (`TranscriptAt.through`).

  ## Main results

  * `out_lim`, `rp_okW`, `smp_okW`
-/

import Rv64mc.Proof.Transcript.SumcheckW.Inv

namespace Rv64mc.Proof.Transcript.SumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckT (BaseM LInv PInv FInv LRegs base_call hdrV_at eq_elem)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rf_simp" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- What a callee's `out` in the frame or the transcript's sponge and stream offset lies above: the stack's limit. -/
theorem out_lim {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState} {claim : E}
    {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) {a : Word}
    (h : (top.toNat - 128 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange (regs .x11) Layouts.Sponge.byteSize a ∨
      a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) : env.stackLimit.toNat ≤ a.toNat := by
  have hta := hS.2.1.1
  rw [h2] at hta
  unfold InFrame at hta
  simp only [Layouts.Transcript.byteSize] at hta
  rcases h with h | h | h
  · omega
  · unfold InRange at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-- `sumcheck_round_poly`'s `out` from the slot `sp + 0x20`: the frame's words above it, or the transcript's sponge
    and stream offset. -/
theorem rp_out {top : Word} {regs r : Reg → Word} {M : MachineState} {a : Word}
    (r10 : r .x10 = top + 18446744073709551488#64) (r11 : r .x11 = regs .x11) (hlim : 160 ≤ top.toNat)
    (h : NextScalar.Out Layouts.ResultVecE.byteSize r M a) :
    (top.toNat - 128 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange (regs .x11) Layouts.Sponge.byteSize a ∨
      a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  simp only [NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, r10, r11] at h
  have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  rcases h with h | h | h
  · rw [e] at h; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

set_option rv_sym.heap true in
/-- The round polynomial (instructions 54 to 61) at the round's state, then the branch on its tag: `Err` (92) where
    the run fails, the sample (66) with the run reduced past the round. -/
theorem rp_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need)
    (hrp : SumcheckRoundPolyW.FnT env p L.sumcheckRoundPoly.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hw : inWindow (regs .x15) (24 * (regs .x16).toNat) = true) (ha : (regs .x15).toNat % 8 = 0)
    (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top) {j : Nat}
    (herr : ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M) ∧
      Run0 t claim eqs regs = none → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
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
  have hrpW := rpW hrp tj cl eqs[j]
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
    rw [rpQ] at hq
    simp only [SumcheckRoundPoly.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero,
      Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag] at hq
    rw [h18'] at hq
    obtain ⟨hPre, hrun, hlen, hpf, hE, hK'⟩ := hY trivial
  · cases hr : (Model.TM.sumcheckRoundPoly (regs .x14).toNat cl eqs[j]).run tj with
    | none => exact herr _ _ ⟨⟨rfl, hB1⟩, by rw [hrun, rest_err hjl hr]⟩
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

/-- `Sponge::sample`'s precondition: the transcript's sponge, at its start, in a caller's frame. -/
theorem sm_pre {env : Env} {M : MachineState} {a top : Word} {t1 : Model.TState} (hT : TranscriptAt env M a t1)
    (hta : top.toNat ≤ a.toNat) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (r : Reg → Word)
    (r2 : r .x2 = top) (r10 : r .x10 = a) : SmS t1.sponge r M := by
  rw [smS]
  unfold Sample.Pre InFrame
  rw [r2, r10]
  have hs := hT.sponge
  simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hs
  simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at ha ⊢
  exact ⟨hs, hta, by omega⟩

/-- `Sponge::sample`'s `out`: the sponge at `a0`. -/
theorem sm_out {r : Reg → Word} {M : MachineState} {a b : Word} (r10 : r .x10 = a) (h : Sample.Out r M b) :
    InRange a Layouts.Sponge.byteSize b := by
  rw [← r10]; exact h

theorem sm_lim {env : Env} {top a b : Word} (hta : top.toNat ≤ a.toNat)
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (h : InRange a Layouts.Sponge.byteSize b) :
    env.stackLimit.toNat ≤ b.toNat := by
  unfold InRange at h; omega

set_option rv_sym.heap true in
/-- The challenge's sample (instructions 66 to 68), the challenge the sponge's and the transcript's sponge sampled,
    then the branch on the challenges' vector being full: never (`grow_one` refuted), so to the push (37). -/
theorem smp_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsa : SmF env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    {j : Nat}
    (hok : ∀ R M, PInv env ret top regs m j R M ∧ SW env t claim eqs regs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m j R M ∧ PW env t claim eqs regs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩, h18', pts, poly, t1, hrun, hlen, hT, hpf, hE, hP, hPl,
    hPf⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  have hsmW := smW hsa t1.sponge
  have hlim0 : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.2.1.1.1; rwa [h2] at this
  have hT2 := hS.2.1.1.2
  have hY : True → _ := fun _ => And.intro (sm_pre hT (top := top + 18446744073709551456#64) (by omega) hT2)
    (And.intro hrun (And.intro hlen (And.intro hT (And.intro hpf (And.intro hE (And.intro hP
      (And.intro hPl hPf)))))))
  clear hrun hlen hT hpf hE hP hPl hPf
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h10 (And.intro h18 (And.intro hK (And.intro hb hl)))))
  clear h10 h18 hK hb hl hB
  rv_symT hp stop [74, 146] with [hL, hlim] using [hsmW]
  · exact hsT.2.2.2
  · exact (hY trivial).1 _ (by rf_simp) (by rf_simp)
  · obtain ⟨hB, h10, h18, hK, hb, hl⟩ := hX.down
    obtain ⟨-, hrun, hlen, hT, hpf, hE, hP, hPl, hPf⟩ := hY trivial
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 (by assumption) hret1_15
      (fun a ha => .inr (.inl (sm_out (by rf_simp) ha)))
      keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hn1 := hret1_14.1
    have hq := hret1_20
    rw [smQ] at hq
    simp only [Sample.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hnM
    have hTr : TranscriptAt env m1 (regs .x11) { t1 with sponge := t1.sponge.sample.2 } :=
      hT.through (top := top + 18446744073709551456#64) (by simpa using hq.2.2) hT2 (by rw [hsp]; omega)
        (proof_safe hS h2 hB (by rw [hsp]; omega)) hn1 hnx (by rw [hsp]; omega)
        fun b hb1 hb2 => by
          rcases hb2 with hb2 | hb2
          · exact hret1_14.getMem_below_next hnx hb2 fun h => hb1 (by
              simpa [Layouts.Sponge.byteSize] using sm_out (by rf_simp) h)
          · exact hret1_14.getMem_above (by rw [hsp]; omega) hb2 fun h => hb1 (by
              simpa [Layouts.Sponge.byteSize] using sm_out (by rf_simp) h)
    refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
      (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18,
      ⟨hK.1, le_trans hK.2.1 hn1, hK.2.2⟩⟩, c, hb.mono hn1, hl⟩, h18', pts, poly, t1, hrun, hlen, hTr, hpf,
      elist_call hret1_14 (fun a ha => sm_lim hta hlim0 (sm_out (by rf_simp) ha)) hE (Or.inr ?_),
      elist_call hret1_14 (fun a ha => sm_lim hta hlim0 (sm_out (by rf_simp) ha)) hP ?_, hPl, ?_, ?_, ?_⟩
    · simp only [List.length_map, hlen, Tactic.rf]
      have := hK.2.1
      omega
    · simp only [Tactic.rf]
      rcases hPf with h0 | ⟨-, hlv⟩
      · exact .inl (by simp [h0])
      · exact .inr (by unfold Env.Live at hlv; simpa using hlv)
    · simp only [Tactic.rf]
      rcases hPf with h0 | ⟨h1, hlv⟩
      · exact .inl h0
      · exact .inr ⟨h1, by unfold Env.Live at hlv ⊢; omega⟩
    · rf_simp; exact hq.1
    · rf_simp; exact hq.2.1
  · have e := congrArg BitVec.toNat (hc.trans h8)
    rw [BitVec.toNat_ofNat] at e
    omega

end Rv64mc.Proof.Transcript.SumcheckW
