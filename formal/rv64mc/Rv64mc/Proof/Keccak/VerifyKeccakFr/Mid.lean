/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.Mid

  `VerifyKeccakW.Mid.nsW` and `VerifyKeccakW.midW` (labels 114 to 264) where the mirror's run returns openings
  (`RunSome`): `committed`'s `Err` refuted by its failing run instead of handed to the epilogue (`nsS`, `midS`).

  ## Main results

  * `nsS`, `midS`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Mid
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep proofSafe_of_owned proofSafe_sp)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (N1S N1Q n1S n1Q)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **`committed` with values** (label 214): `next_scalar` into `sp + 0x560`, its `Err` refuted (`hsome`), else label
    231 with `I231W`. -/
theorem nsS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 2544 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hd12 : (regs .x13).toNat ≤ 12)
    (hsome : RunSome regs t inst output)
    (hok : ∀ R M, I231W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩, h10, segment, lanePt, last, tk, ⟨hrun, htr⟩, hPW, h22,
    h23⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hx := hC.tO.1.2
  simp only [Layouts.Transcript.byteSize] at hx
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hns' := nsM (ret := ret) (regs := regs) (m := m) (s := 18446744073709550448#64) hns hnsP hC.tO hlim
    hW.top_le h16 (by decide) (by decide) (by decide) tk
  have hNs : ∀ r : Reg → Word, r .x2 = top + 18446744073709549072#64 → r .x10 = top + 18446744073709550448#64 →
      r .x11 = regs .x11 → N1S env tk r M := fun r r2 r10 r11 => by
    obtain ⟨-, -, -, hap2⟩ := frs hC.tO hB hlim hW.top_le (a := top + 18446744073709550448#64) (n := 24)
      (by omega) (by omega)
    rw [n1S]
    refine ⟨by rw [r11]; exact htr,
      ⟨(by rw [r2, r11]; unfold InFrame; rw [hsp]; simp only [Layouts.Transcript.byteSize]; omega),
      by rw [r2, r10]; unfold InFrame; rw [hsp, hsl]; simp only [Layouts.ResultE.byteSize]; omega, ?_, ?_, ?_⟩⟩
    · rw [r2, r11]
      exact proofSafe_sp (proofSafe_of_owned hB.2.2.1) (by omega)
    · rw [r10, r11]; unfold Apart; rw [hsl]; simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]; omega
    · rw [r10, r11]; exact hap2
  have hseg : 1 < (shOf regs).segments := (segments_le (sh := shOf regs) hd12).1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x10 = 12#64 := ⟨h2, h19, h20, h27, h10⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV (And.intro hW8 (And.intro hPW (And.intro h22
    (And.intro h23 hNs)))))))
  clear hB hF hV hW8 h2 h19 h20 h27 hPW h22 h23 hNs htr
  rv_introT hR
  rv_symT hp stop [450, 462] with [hL, hlim] using [hns']
  · rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
    omega
  · unfold TrPre; exact ⟨rfl, rfl, rfl, hX.down.1⟩
  · exact hX.down.2.2.2.2.2.2.2 _ (by rg) (by rg) (by rg)
  all_goals
    unfold NsPost at hret1_16
    obtain ⟨b1, f1⟩ := hret1_16
    obtain ⟨-, hF, hV, hW8, hPW, h22, h23, -⟩ := hX.down
    have hn1 := hret1_14.1
    rw [n1Q] at hret1_17
    unfold NextScalar.Post at hret1_17
    have hr := hrun.trans (afterLast_run hseg tk)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_17
    have hlay := env.layout
  · rcases hns : StateT.run Model.TM.nextScalar tk with _ | ⟨v, t'⟩
    · rw [hns] at hret1_17
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at hret1_17
      rw [hret1_17.1] at hc
      exact absurd hc (by decide)
    rw [hns] at hret1_17
    obtain ⟨⟨-, e1, e2⟩, htr'⟩ := hret1_17
    simp only [Layouts.ResultE.Ok.f0, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero] at e1 e2
    have kk : ∀ b : Word, b.toNat < (env.next M).toNat ∨
        (top.toNat - 2544 ≤ b.toNat ∧ b.toNat < top.toNat - 1168) → MachineState.getMem m1 b = M.getMem b :=
      fun b hb => keep1_2 b (by rw [hsp]; omega) fun ho => by
        have := ns_out_hi hT hx hlim (by rg) (by rg) ho
        omega
    obtain ⟨hpt, h26, h21, hWt, hWl, hsg⟩ := hPW
    have e18 := fk_rd (c := 18446744073709549096#64) f1 hlim (by decide) (by decide) (by decide)
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk hF f1 hlim (by decide),
      ly_vec_fk hV f1 hn1 hlim (by decide) (by decide) (by decide) (by decide), by rw [e18]; exact hW8.mono hn1, b1⟩,
      segment, lanePt, last, v, t', ⟨hr.trans (run_bind_some hns), htr'⟩,
      ⟨muW_keep hpt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn1 fun b hb => kk b (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; omega), by simp only [Tactic.rf]; exact h26,
        by simp only [Tactic.rf]; exact h21, by rw [e18]; exact hWt.keep fun b hb => kk b (.inl (by
          unfold InRange at hb; unfold Env.Live at hWl
          simp only [List.length_map, weightsOf_length, Layouts.E.byteSize] at hb; omega)),
        by rw [e18]; unfold Env.Live at hWl ⊢; omega, hsg⟩,
      by simp only [Tactic.rf]; exact h22, by simp only [Tactic.rf]; exact h23,
      by simp only [Tactic.rf]; exact e1, by simp only [Tactic.rf]; exact e2⟩
  · rcases hns : StateT.run Model.TM.nextScalar tk with _ | ⟨v, t'⟩
    · exact absurd (hr.trans (run_bind_none hns)) hsome
    rw [hns] at hret1_17
    simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero] at hret1_17
    exact absurd hret1_17.1.1 hc

/-- **From the lanes' kernel to the first layer with values** (labels 114 to 264): to `J264W` (`hk`), or to an
    abort; `committed`'s `Err` refuted (`hsome`). -/
theorem midS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needB needP needK needD needM needF needS needV : Nat}
    (hnA : 2544 + needA ≤ need) (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need)
    (hnB : 2544 + needB ≤ need) (hnP : 2544 + needP ≤ need) (hnK : 2544 + needK ≤ need)
    (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need) (hnF : 2544 + needF ≤ need)
    (hnS : 2544 + needS ≤ need) (hnV : 2544 + needV ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h
  have hT : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  exact paW env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC (fun q R M h =>
    wlW env p i L hp hL hnB hnP hbm hpb hstop hstk h16 hW hC hT q
      (pkW env p i L hp hL hnK hnP hek hpb hstop hstk h16 hW hC hT hd12
        (pdW env p i L hp hL hnD hnM hnP hnF hdt hem hpb hsf hstop hstk h16 hW hC hP h2 hT
          (nsS env p i L hp hL hnS hns hnsP hstop hstk h16 hW hC hT hd12 hsome
            (lyW env p i L hp hL hnK hnV hek hvl hstop hstk h16 hW hC hP h2 hT hls hd12 hk))))
      1600 R M ⟨0, rfl, h⟩) R M h

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.nsS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.nsS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.midS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.midS
