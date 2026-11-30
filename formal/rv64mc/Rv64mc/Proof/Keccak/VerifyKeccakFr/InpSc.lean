/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.InpSc

  `verify_keccak`'s inputs' `sumcheck` and `open` where the mirror's run returns openings (labels 441 to 488):
  `Inp.i441W` and `Inp.i480W` re-run with `XO`, the committed outputs' point fresh, kept (`xo_keepScF`: `s0` and the
  pointer at `sp + 0x150` kept, `NEXT` not lower); the `sumcheck`'s `Err` is refuted by `RunSome`.

  ## Main results

  * `xo_keepScF`, `i441F`, `i480F`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Inp
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **`XO` kept** by `s0` kept, `Lo` (which keeps the pointer at `sp + 0x150`) and `NEXT` not lower. -/
theorem xo_keepScF {env : Env} {top : Word} {m M X : MachineState} {x x' : Word} (h : XO env top m M x)
    (hx : x' = x) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hlo : Lo top M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : XO env top m X x' := by
  have e : (top + 18446744073709549408#64).toNat = top.toNat - 2544 + 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  subst hx
  unfold XO at h ⊢
  rw [hlo _ (by omega) (by omega)]
  exact h.imp_right fun h => h.mono hn

set_option rv_sym.heap true in
/-- **The inputs' `sumcheck` with values** (label 441 to 480), or its `Err` where the run fails. -/
theorem i441F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hsf : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, J480F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2', h19, h20, h27, h4, hF, hC2, h23, h22, h8, hB⟩, claim, outs, tk, ⟨hrun, hTk⟩, hCA, hOut⟩, hXo⟩
  have hXo' := fun (_ : True) => hXo
  clear hXo
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have hsc' := scK (ret := ret) hsc hC.tO hlim hW.top_le h16 hT hzS tk claim.value
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x20 = regs .x13 := ⟨h2', h27, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hK : (F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64)) ∧
      (R .x8 = 18446744073709551615#64 ∨
        VecOk env M (R .x8) (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64))) :=
    ⟨⟨hF, hC2, h23, h22⟩, h8⟩
  have hv0 := eAt_words hCA.2.2.2
  simp only [Layouts.KeccakClaim.value, BitVec.add_assoc, BitVec.reduceAdd] at hv0
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hsf (And.intro hTk (And.intro hCA (And.intro hOut
    hrun))))))
  clear hB h2' h27 hC2 hF h23 h22 h8 hsf hK hTk hCA hOut hrun
  rv_introT hR
  rv_symT hp stop [960, 130] with [hL, hlim, h16] using [hsc']
  · unfold ScK ScPre
    exact ⟨⟨rfl, rfl, rfl, .inr hX.down.2.2.1, hX.down.1⟩, hX.down.2.2.2.1, hv0.1, hv0.2, rfl, rfl, rfl⟩
  all_goals unfold ScKQ at hret1_16
  all_goals obtain ⟨hpost, hh1, hval⟩ := hret1_16
  all_goals unfold ScPost at hpost
  all_goals obtain ⟨b1, k1, hv⟩ := hpost
  all_goals have hK1 := i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 := hK1.1.1.1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact absurd (sc_none hval hc hX.down.2.2.2.2.2.2) hsome
  all_goals
    obtain ⟨low, v, t1, hR1, hS, hv1, hv2, hne⟩ := sc_ok hval hc_1 hX.down.2.2.2.2.2.2
    have hv' := vecOk_of (hv (by assumption))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    have hlo := lo_fk k1 hlim (by decide)
    refine hk _ _ ⟨⟨⟨rfl, rfl, hK1, ⟨_, hv'⟩, b1⟩, claim, outs, low, v, t1, hR1,
      claimLo hX.down.2.2.2.2.1 hlim hh1 hlo, outsK hX.down.2.2.2.2.2.1 hlim hh1 hlo rfl rfl, hS, hv1, hv2, ?_,
      h19, rfl, hne⟩, xo_keepScF (hXo' trivial) rfl hlim hlo hret1_14.1⟩
  · exact absurd (ltw hc (by decide)) (by omega)
  · exact seg_dispatch _ hd12 9 12 (ltw hc (by decide)) (lew hc_2 (by decide)) (by decide)
  · exact seg_dispatch _ hd12 7 8 (ltw hc (by decide)) (lew hc_3 (by decide)) (by decide)
  · exact seg_dispatch _ hd12 5 6 (ltw hc (by decide)) (lew hc_4 (by decide)) (by decide)
  · have := lew hc_5 (by decide)
    have := new hc_6 (by decide)
    exact seg_dispatch _ hd12 3 3 (ltw hc (by decide)) (by omega) (by decide)
  · exact seg_dispatch _ hd12 2 2 (by rw [eqw hc (by decide)]) (by rw [eqw hc (by decide)]) (by decide)
  · have := lew hc_7 (by decide)
    have := new hc (by decide)
    exact seg_dispatch _ hd12 0 1 (Nat.zero_le _) (by omega) (by decide)
  · exact seg_dispatch _ hd12 4 4 (by rw [eqw hc (by decide)]) (by rw [eqw hc (by decide)]) (by decide)

set_option rv_sym.heap true in
/-- **The inputs' `open` with values** (label 480 to 488). -/
theorem i480F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpenW.FnT env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hk : ∀ R M, J488F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J480F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2', h27, hK, hS, hB⟩, claim, outs, low, v, tk, ⟨hrun, hTk⟩, hCA, hOut, hlow, h17, h28, h16',
    h19, h20, hne⟩, hXo⟩
  have hXo' := fun (_ : True) => hXo
  clear hXo
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have hsg := segments_le (sh := shOf regs) hd12
  have hop' := opK (ret := ret) hop hC.tO hlim hW.top_le h16 hT tk claim v (regs .x12).toNat (regs .x13).toNat
    (shOf regs).segments
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 ∧ R .x17 = (Model.limbs v).1 ∧ R .x28 = (Model.limbs v).2 ∧
    R .x16 = BitVec.ofNat 64 (shOf regs).segments := ⟨h2', h27, h19, h20, h17, h28, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hTk (And.intro hCA (And.intro hOut
    (And.intro hlow hrun)))))))
  clear hB h2' h27 hK hS hTk hCA hOut hlow hrun
  rv_introT hR
  rv_symT hp stop [976] with [hL, hlim, h16] using [hop']
  · unfold OpK OpPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hX.down.2.1.1.2.1, hX.down.1⟩, hX.down.2.2.2.1, hX.down.2.2.2.2.1, rfl, rfl,
      by rw [hls]; rfl, rfl, by omega, rfl, rfl, hsg.2.1⟩
  · unfold OpKQ at hret1_16
    obtain ⟨hpost, hh1, hval⟩ := hret1_16
    unfold OpPost at hpost
    obtain ⟨b1, k1, hv⟩ := hpost
    obtain ⟨c, hS⟩ := hX.down.2.2.1
    have hlo := lo_fk k1 hlim (by decide)
    exact hk _ _ ⟨⟨⟨rfl, rfl, i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1, ⟨c, hS.mono hret1_14.1⟩, hv,
      b1⟩,
      claim, outs, low, v, tk, hX.down.2.2.2.2.2.2.2, claimLo hX.down.2.2.2.2.1 hlim hh1 hlo,
      outsK hX.down.2.2.2.2.2.1 hlim hh1 hlo rfl rfl, hX.down.2.2.2.2.2.2.1.keep hh1, hval, hne⟩,
      xo_keepScF (hXo' trivial) rfl hlim hlo hret1_14.1⟩

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.xo_keepScF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.xo_keepScF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.i441F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.i441F

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.i480F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.i480F
