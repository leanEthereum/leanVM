/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinQ

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c6 and part 7 composed. Part 7c6 is the final level past
  its glued loop (template steps 849 to 875, program counters 1698 to 1750): the bound `1 << mu <= folded.len()`
  (else `slice_index_fail`), `multilinear_eval` of the folded scalars at the challenges into `sp + 0x1e8` (its `Err`
  to the exit), `E::mul`, and the exit. `fin7` is the whole final level, from `BInv` at the final level (pc 1298) to
  the exit (pc 1250) or an abort: what `sn_ok`'s `hfin` asks.

  ## Main definitions

  * `MePre`

  ## Main results

  * `sliceE_le`, `f17_ok`, `fin7`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinP

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `multilinear_eval`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MePre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Multilinear.MultilinearEvalET.PreT env regs m

/-- A `SliceE`'s first `k` elements, `k` at most its length. -/
theorem sliceE_le {env : Env} {q n k : Word} (h : SliceE env q n) (hk : k.toNat ≤ n.toNat) : SliceE env q k := by
  by_cases h0 : k.toNat = 0
  · exact .inl h0
  rcases h with h | ⟨hw, ha⟩
  · omega
  · exact .inr ⟨inWin_mono hw (by omega), ha⟩

set_option rv_sym.heap true in
/-- **The final evaluation** (steps 849 to 875): the folded scalars' bound (else `slice_index_fail`),
    `multilinear_eval` (table the folded scalars' first `x25`, point the challenges), its `Err` to the exit,
    `E::mul`, the exit. -/
theorem f17_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needF needE : Nat} (hnM' : 704 + needM ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hme : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Fc3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, M⟩ := by
  have hme' : HoldsT env p L.multilinearEvalE.idx needM (MePre env) (fun _ _ _ _ => True)
      (Spec.Whir.SretOut 24)
      (Stop := AbortStop) := by
    unfold MePre; exact hme
  intro R M ⟨h2, hC, hS, hF⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS hC))
  clear hF hS hC hB
  rv_symT hp stop [1250] with [hL, hlim] using [hme', hsif, hmul]
  all_goals
    obtain ⟨hF, hS, hC⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · unfold MePre Multilinear.MultilinearEvalET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      Tactic.rf_get_x14, reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    exact ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, sliceE_le hS (BitVec.le_def.1 hc), hC⟩
  all_goals
    have hout := fun a (ha : InRange (top + 18446744073709551400#64) 24 a) =>
      fr_out (top := top) (by omega) (by decide) (by decide) ha
    have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
    obtain ⟨hF1, -, -⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_16 hret2_15 (fun a ha => .inl (hout a ha))
      keep2_1 hT.1 hT.2
  · exact hexit _ _ ⟨rfl, hF1.1.base⟩
  have hT2 := tr_frame hF1.1.base hO0 (by tn) (by omega) hret3_14 fun _ h => h.elim
  obtain ⟨hF2, -, -⟩ := fin_call hF1 hO0 hlim htr hro hret3_14 hret3_18 hret3_15 (fun _ h => h.elim)
    (fun a ha _ => keep3_1 a ha) hT2.1 hT2.2
  exact hexit _ _ ⟨rfl, hF2.1.base⟩

/-- **Part 7, the final level**: from `BInv` at the final level (pc 1298) to the exit (pc 1250) or an abort, given
    its seventeen callees and the exit's continuation. -/
theorem fin7 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needS needP needM needL needF needA needV needFE needSC needC needI needB needW
      needML needE : Nat}
    (hnN : 704 + needN ≤ need) (hnG : 704 + needG ≤ need) (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hnM : 704 + needM ≤ need) (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need) (hnA : 704 + needA ≤ need)
    (hnV : 704 + needV ≤ need) (hnFE : 704 + needFE ≤ need) (hnSC : 704 + needSC ≤ need)
    (hnC : 704 + needC ≤ need) (hnI : 704 + needI ≤ need) (hnB : 704 + needB ≤ need) (hnW : 704 + needW ≤ need)
    (hnML : 704 + needML ≤ need) (hnE : 704 + needE ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsq : SampleQueriesT.specT env p L.sampleQueries.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmk : Transcript.MerkleT.specT env p L.merkle.idx needM)
    (hlo : LanesOfT.specT env p L.closure0.idx needL) (hfr : FoldRowT.specT env p L.foldRow.idx needF)
    (hat : SubspaceAtT.specT env p L.«at».idx needA) (hne : NovelEvalT.specT env p L.novelEval.idx needV)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx needFE)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needSC)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    (hsif : Aborts env p L.sliceIndexFail.idx needI)
    (heb : EvaluateBasisT.specT env p L.closure1.idx needB)
    (hgw : GluedWeightEvaluateT.specT env p L.evaluate.idx needW)
    (hme : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx needML)
    (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ :=
  have hfin := f17_ok env p i L hp hL hnML hnI hnE hme hsif hmul hstop hstk h16 hW hre hpre hexit
  fin7ab env p i L hp hL hnN hnG hnS hnP hnM hnL hnF hnA hnV hns hgc hsq hpb hmk hlo hfr hat hne hstop hstk h16 hW
    hre hpre hexit
    (f10_ok env p i L hp hL hnFE hfe hstop hstk h16 hW hre hpre
      (f11_ok env p i L hp hL hnSC hsc hstop hstk h16 hW hre hpre
        (f12_ok env p i L hp hL hnC hcat hstop hstk h16 hW hre hpre hexit
          (f13_ok env p i L hp hL hnC hnI hcat hsif hstop hstk h16 hW hre hpre
            (f14_ok env p i L hp hL hnB heb hstop hstk h16 hW hre hpre
              (gloop env p i L hp hL hnW hnI hnE hgw hsif hmul hstop hstk h16 hW hre hpre hexit hfin) hfin)))))

end Rv64mc.Proof.Whir.VerifyWhirT

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirT.fin7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirT.fin7
