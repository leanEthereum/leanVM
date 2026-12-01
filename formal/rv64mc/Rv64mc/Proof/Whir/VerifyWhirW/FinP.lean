/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinP

  The final level's terminal evaluation in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 849 to 875), the twin of `VerifyWhirB.f17_okB`: from `FinDefs.Fc3F` to `XF`, and what the glued
  loop (`FinP2`) shares with it. The run is `fR`'s: `multilinear_eval` of the folded scalars' first `2^mu` at the
  challenges (`MeF`: `MeW` with `multilinear_eval`'s functional total contract), its `Err` the run's failure and
  `x25` its payload (`ResultEAt`'s `none` case); then `E::mul` of the terminal weight and the residual
  (`Model.eMul_eq`) and the comparison with `sumcheck`'s claim, branchless (`fp_tag`): `x25` is `Ok`'s niche exactly
  where `TM.require` passes.

  ## Main definitions

  * `fpMeS`, `fpMeQ`, `MeF`

  ## Main results

  * `meF_of`, `fp_tag`, `fp_limbs_eq`, `fp_fR_none`, `fp_fR_some`, `f17_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundM
import Rv64mc.Proof.Whir.VerifyWhirW.After
import Rv64mc.Proof.Whir.VerifyWhirB.FinPB
import Rv64mc.Spec.Multilinear.MultilinearEvalE
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB (Fc3B FVB FdB ChB X25 GwW MeW muOf LOf FOf aOf cN mleN_eq)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM MePre fin_call tr_frame fr_out sliceE_le)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The callees' functional forms -/

/-- `multilinear_eval`'s functional precondition, sealed for the executor. -/
@[irreducible] def fpMeS (env : Env) (mle pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Multilinear.MultilinearEvalE.Pre env mle pt regs m

/-- `multilinear_eval`'s functional postcondition, sealed for the executor. -/
@[irreducible] def fpMeQ (mle pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.MultilinearEvalE.Post mle pt regs m r' m'

/-- **`multilinear_eval` with no abort and its value**: `MeW` with the functional contract. -/
def MeF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, HoldsT env p i need
    (fun r m => ((MePre env r m ∧ Fits env Multilinear.MultilinearEvalEB.mleBudget r m) ∧
        ((r .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x11) (16 * (r .x12).toNat)) ∧
        ((r .x14).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x13) (16 * (r .x14).toNat))) ∧ fpMeS env mle pt r m)
    (fun regs m r' m' => (True ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalEB.mleBudget regs m) ∧
      fpMeQ mle pt regs m r' m')
    (Spec.Whir.SretOut 24)

/-- `MeF` from `MeW` and `MultilinearEvalEW.FnT` (unfolded). -/
theorem meF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : MeW env p i need)
    (hs : ∀ mle pt, HoldsT env p i need
      (fun regs m => Multilinear.MultilinearEvalET.PreT env regs m ∧
        Spec.Multilinear.MultilinearEvalE.Pre env mle pt regs m)
      (Spec.Multilinear.MultilinearEvalE.Post mle pt) (Spec.Whir.SretOut 24) (Stop := AbortStop)) :
    MeF env p i need := by
  intro mle pt
  unfold fpMeS fpMeQ
  have hB' : HoldsT env p i need
      (fun r m => (MePre env r m ∧ Fits env Multilinear.MultilinearEvalEB.mleBudget r m) ∧
        ((r .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x11) (16 * (r .x12).toNat)) ∧
        ((r .x14).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x13) (16 * (r .x14).toNat)))
      (fun regs m _ m' => True ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalEB.mleBudget regs m)
      (Spec.Whir.SretOut 24) := by
    unfold MePre; exact hB
  exact (hB'.and_both (hs mle pt)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ =>
      ⟨⟨he, hs', hst, hn, ⟨hP, by have := hP.1.1; unfold MePre at this; exact this, hA⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The terminal evaluation's values -/

/-- The branchless comparison: `Ok`'s niche exactly where both limbs agree, else `0x14`. -/
theorem fp_tag (a b c d : Word) :
    BinOp.ult.eval 0#64 (a ^^^ c ||| b ^^^ d) + 18446744073709551615#64 ||| 20#64 =
        BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ↔ a = c ∧ b = d := by
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h; simp [BinOp.eval, Layouts.ResultUnit.Ok.tag]
  · have hne : a ^^^ c ||| b ^^^ d ≠ 0#64 := by
      intro h0
      apply h
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
        have := congrArg (fun x => BitVec.getLsbD x i) h0 <;> simp at this <;> simp_all
    have : BitVec.ult 0#64 (a ^^^ c ||| b ^^^ d) = true := by
      rw [BitVec.ult_iff_lt, BitVec.lt_def]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simp [h0]))
    simp [BinOp.eval, this, h, Layouts.ResultUnit.Ok.tag]

/-- Two elements with the same limbs are equal. -/
theorem fp_limbs_eq {x y : E} : (Model.limbs x).1 = (Model.limbs y).1 ∧ (Model.limbs x).2 = (Model.limbs y).2 ↔
    x = y := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Model.ofLimbsW_limbs x, ← Model.ofLimbsW_limbs y, Prod.ext h1 h2]
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- **`fR` fails where `multilinear_eval` does.** -/
theorem fp_fR_none {d : LvD} {folded tail : List E} {cl w : E} {tk : Model.TState}
    (h : Model.multilinearEvalRust (folded.take (2 ^ ((d.logN - d.alphas.length) % 64))) tail = none) :
    (fR d folded tail cl w).run tk = none := by
  simp only [fR, h, Model.TM.ofOption]
  rfl

/-- **`fR` is the final comparison** where `multilinear_eval` returns. -/
theorem fp_fR_some {d : LvD} {folded tail : List E} {cl w v : E} {tk : Model.TState}
    (h : Model.multilinearEvalRust (folded.take (2 ^ ((d.logN - d.alphas.length) % 64))) tail = some v) :
    (fR d folded tail cl w).run tk = if w * v = cl then some ((), tk) else none := by
  simp only [fR, h, Model.TM.ofOption]
  rfl

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **The terminal evaluation with values** (steps 849 to 875): `f17_okB` with `multilinear_eval`'s result read off
    its functional contract, the product and the comparison: `x25` the run's at the exit. -/
theorem f17_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needF needE : Nat} (hnM' : 704 + needM ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hme : MeF env p L.multilinearEvalE.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, Fc3F env ret top regs m lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hC, hS, hF⟩, hV, h25, hFd, hCh, hbud⟩, s, rate, rest', c, al, rs, sub, folded, tail, cl, w,
    ⟨hRd, hFo, htl, hte, h18, h21, hal⟩, hTW, h20, h24, hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hmu30 : muOf regs lv ≤ 30 := by
    exact Nat.le_trans (Nat.sub_le _ _) (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).2.1
  have hp2 : 2 ^ muOf regs lv < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h25n : (R .x25).toNat = 2 ^ muOf regs lv := by
    rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp2]
  -- the values: the residual's table and point
  have htlen : tail.length = muOf regs lv := by rw [← htl, hCh.1]
  have hfl : folded.length = cN regs lv := by rw [← hFo.1, hFd.1]
  have hmle : (folded.take (2 ^ muOf regs lv)).length = 2 ^ muOf regs lv := by
    rw [List.length_take, hfl]; unfold cN; omega
  have hmuL : (lvd regs cfg basis lv rate rest' s c al rs sub).logN -
      (lvd regs cfg basis lv rate rest' s c al rs sub).alphas.length = muOf regs lv := by
    show LOf regs - al.length = _
    rw [hal]
  have hmeF := hme (folded.take (2 ^ muOf regs lv)) tail
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hV (And.intro h25n (And.intro hFd
    (And.intro hCh hbud)))))))
  have hZ := PLift.up (And.intro hFo (And.intro hte (And.intro h18 (And.intro h21 (And.intro h20 (And.intro h24
    (And.intro hRun (And.intro htlen (And.intro hfl (And.intro hmle hmuL))))))))))
  clear hF hS hC hB hV h25 hFd hCh hbud h25n hFo hte h18 h21 h20 h24 hRun htlen hfl hmle hmuL hRd htl hTW hal
  rv_symT hp stop [1250] with [hL, hlim] using [hmeF, hsif, hmul]
  all_goals
    obtain ⟨hF, hS, hC, hV, h25n, hFd, hCh, hbud⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · intro _ _ _ _ _ _
    exfalso
    have := BitVec.lt_def.1 hc
    rw [hFd.1, h25n] at this
    unfold cN at this
    omega
  · unfold MePre Multilinear.MultilinearEvalET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      Tactic.rf_get_x14, reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    exact ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, sliceE_le hS (BitVec.le_def.1 hc), hC⟩
  · rw [mleN_eq (mu := muOf regs lv) ?_ ?_]
    · exact hbud
    · rg; exact h25n
    · rg; exact hCh.1
  · refine .inr (.inl ?_)
    have := hFd.2
    rw [h25n]
    unfold cN at this
    generalize 2 ^ muOf regs lv = P at this ⊢
    omega
  · refine .inr (.inl ?_)
    rw [hCh.1]
    exact hCh.2
  · obtain ⟨hFo, hte, -, -, -, -, -, htlen, hfl, hmle, -⟩ := hZ.down
    unfold fpMeS Spec.Multilinear.MultilinearEvalE.Pre
    rg
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    have hfd := hFd.2
    have hch := hCh.2
    unfold cN at hfd
    refine ⟨⟨.inr (by omega), by simp only [Layouts.ResultE.byteSize]; omega⟩, ⟨?_, ?_⟩, ?_, ⟨?_, hte⟩, ?_⟩
    · rw [List.length_map, hmle]
      apply BitVec.eq_of_toNat_eq
      rw [h25n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp2]
    · rw [List.map_take]; exact Rv64mc.Proof.Whir.EListAt.take hFo.2 _
    · unfold Env.Live; rw [hmle]; simp only [Layouts.E.byteSize]; omega
    · rw [List.length_map]
      apply BitVec.eq_of_toNat_eq
      rw [hCh.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htlen]
    · unfold Env.Live; rw [htlen]; simp only [Layouts.E.byteSize]; omega
  all_goals
    have hout := fun a (ha : InRange (top + 18446744073709551400#64) 24 a) =>
      fr_out (top := top) (by omega) (by decide) (by decide) ha
    have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
    obtain ⟨hF1, rd2, -⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_18 hret2_15 (fun a ha => .inl (hout a ha))
      keep2_1 hT.1 hT.2
    obtain ⟨hFo, hte, h18, h21, h20, h24, hRun, htlen, hfl, hmle, hmuL⟩ := hZ.down
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kH2 : HeapKept env M m2 := HeapKept.of_frame hret2_14 hnM fun b hb => by
      have := hout b hb; omega
    have kT2 : ∀ y : Word, top.toNat ≤ y.toNat → m2.getMem y = M.getMem y := fun y hy =>
      rd2 y (by omega) fun ha => by have := hout y ha; omega
    have hRun2 := runAt_call hRun hB.2.2.1 kH2 kT2
    have hq := hret2_17
    unfold fpMeQ Spec.Multilinear.MultilinearEvalE.Post at hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    have hmod : (lvd regs cfg basis lv rate rest' s c al rs sub).logN -
        (lvd regs cfg basis lv rate rest' s c al rs sub).alphas.length = muOf regs lv % 64 := by
      rw [hmuL, Nat.mod_eq_of_lt (by omega)]
    have e8 : top + 18446744073709551400#64 + BitVec.ofNat 64 8 = top + 18446744073709551408#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551408#64 + BitVec.ofNat 64 8 = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
    have e0 : top + 18446744073709551400#64 + BitVec.ofNat 64 0 = top + 18446744073709551400#64 := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- `multilinear_eval`'s `Err`: the run fails, `x25` its payload
    rcases hr : Model.multilinearEvalRust (folded.take (2 ^ muOf regs lv)) tail with _ | v
    · rw [hr] at hq
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.f0, e0, e8] at hq
      obtain ⟨tk, hG, -⟩ := hRun2
      have hGn : G = none := by
        rw [hG]
        exact fp_fR_none (by rw [hmod, Nat.mod_mod, Nat.mod_eq_of_lt (show muOf regs lv < 64 by omega)]; exact hr)
      subst hGn
      exact hexit _ _ ⟨rfl, hF1.1.base, hq.2⟩
    · rw [hr] at hq
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, e0] at hq
      exact absurd hq.1 hc
  · -- the product and the comparison
    have hT2 := tr_frame hF1.1.base hO0 (by tn) (by omega) hret3_14 fun _ h => h.elim
    obtain ⟨hF2, -, -⟩ := fin_call hF1 hO0 hlim htr hro hret3_14 hret3_19 hret3_15 (fun _ h => h.elim)
      (fun a ha _ => keep3_1 a ha) hT2.1 hT2.2
    have kH3 : HeapKept env m2 m3 := HeapKept.of_frame hret3_14 hF1.1.base.1.1.2.1 fun _ h => h.elim
    have kT3 : ∀ y : Word, top.toNat ≤ y.toNat → m3.getMem y = m2.getMem y := fun y hy =>
      keep3_1 y (Tactic.le_of_toNat (by omega))
    obtain ⟨tk, hG, hTk⟩ := runAt_call hRun2 hF1.1.base.2.2.1 kH3 kT3
    rcases hr : Model.multilinearEvalRust (folded.take (2 ^ muOf regs lv)) tail with _ | v
    · rw [hr] at hq
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, e0] at hq
      rw [hc] at hq
      exact absurd hq.1 (by decide)
    rw [hr] at hq
    simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.f0, e0, EAt, Layouts.E.c0, Layouts.E.c1,
      e8, e16, BitVec.add_zero] at hq
    obtain ⟨-, hv1, hv2⟩ := hq
    have hG' : G = if w * v = cl then some ((), tk) else none := by
      rw [hG]
      exact fp_fR_some (by rw [hmod, Nat.mod_mod, Nat.mod_eq_of_lt (show muOf regs lv < 64 by omega)]; exact hr)
    have hprod : Model.eMul (R Reg.x20, R Reg.x24)
        (MachineState.getMem m2 (top + 18446744073709551408#64),
          MachineState.getMem m2 (top + 18446744073709551416#64)) = Model.limbs (w * v) := by
      rw [h20, h24, hv1, hv2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
    apply hexit
    refine ⟨rfl, hF2.1.base, ?_⟩
    simp only [Tactic.rf_get_x25]
    rw [hprod, h18, h21]
    by_cases heq : w * v = cl
    · simp only [heq, ↓reduceIte] at hG'
      subst hG'
      exact ⟨(fp_tag _ _ _ _).2 (fp_limbs_eq.2 heq), hTk⟩
    · simp only [heq, ↓reduceIte] at hG'
      subst hG'
      exact fun h => heq (fp_limbs_eq.1 ((fp_tag _ _ _ _).1 h))

end Rv64mc.Proof.Whir.VerifyWhirW
