/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidD

  The non-final level's OOD point, its grind and the queries in `verify_whir::<verify_stacked_opening::{closure#1}>`'s
  no-abort proof (template steps 285 to 324, `VerifyWhirT.ro_ok`'s, `gc1_ok`'s and `sq_ok`'s): `read_ood(mu)` with no
  abort (`RoW`: `mu ≥ 6` at a non-final level, the heap holding `roN mu`), `grind_check(17)` (`GcW`, the tag from
  `read_ood` unless `Err`), `sample_queries(q)` (`SqW`, `q ≥ 1` from `whir_queries`' table, so no ground challenge
  left unless `Err`). The spills of `high` at `sp + 0x98`, `0xa0` overwrite words `RB` does not read (`rb_keep_nx`).
  Every part also carries the `mu` spill at `sp + 0x120` (`read_ood`'s `a2`, not in `N3B`), `merkle`'s leaf words in
  `x9` and the rounds' length (`wr_keep`).

  ## Main definitions

  * `RoW`, `SqW`

  ## Main results

  * `rb_keep_nx`, `sub_keep`, `wr_keep`, `glen_keep`, `mu_six`, `q_pos`, `ro_okB`, `gc1_okB`, `sq_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirB.RoundS
import Rv64mc.Proof.Whir.ReadOodB
import Rv64mc.Proof.Whir.SampleQueriesB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (N3 N4 N5 N6 NM NX HS OP BaseM LvM RdW nm_st nm_call pc_keep sl_of_vecT
  own_of_vecT glued_st_m fr_store ownSlice_mono)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `read_ood` with no abort and its heap use (`BoolB2a5.readOodW`'s form). -/
def RoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ReadOodB.PreB env)
    (fun r m r' m' => ReadOodB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ReadOodB.roBudget r m)
    (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize)

/-- `sample_queries` with no abort and its heap use (`BoolB2a.sampleQueriesW`'s form). -/
def SqW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SampleQueriesB.PreBP env)
    (fun r m r' m' => SampleQueriesB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SampleQueriesB.sqBudget r m)
    (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize)

/-- **`RB` kept** by a memory as in `rb_keep`, agreeing on the level's frame words only outside `NX`. -/
theorem rb_keep_nx {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv a k k' : Nat} {M X : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k)
    (hf : ∀ j, j < (foldsOf (LOf regs)).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 → ¬ NX c.toNat →
      X.getMem (top + c) = M.getMem (top + c))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    RB env top regs fp N0 lv a k' X := by
  obtain ⟨hl, ha, hx⟩ := h
  have k312 := hk 18446744073709551312#64 (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lX lM
  refine ⟨xl_keep hl fun c hc => hk c ?_ ?_ ?_, by rw [lX, k312, ← lM]; exact ha,
    xb_keep hx hG hn hb (Nat.le_refl _) hf (fun c hc => hk c ?_ ?_ ?_) hg⟩
  iterate 3 rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The subspace's two lengths kept** by a memory agreeing on their words (`sp + 0x150`, `sp + 0x168`). -/
theorem sub_keep {top : Word} {M X : MachineState} {n : Nat}
    (h : (vecLen M (top + 18446744073709551232#64)).toNat = n ∧ (vecLen M (top + 18446744073709551256#64)).toNat = n)
    (k1 : X.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64))
    (k2 : X.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64)) :
    (vecLen X (top + 18446744073709551232#64)).toNat = n ∧ (vecLen X (top + 18446744073709551256#64)).toNat = n := by
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  simp only [BitVec.reduceAdd] at l1X l1M l2X l2M
  rw [l1X, l2X, k1, k2, ← l1M, ← l2M]
  exact h

/-- **The `mu` spill and the rounds' length kept** by a memory agreeing on their words (`sp + 0x120`,
    `sp + 0x1c0`). -/
theorem wr_keep {top : Word} {M X : MachineState} {n f : Nat}
    (hw : (M.getMem (top + 18446744073709551200#64)).toNat = n)
    (hr : (vecLen M (top + 18446744073709551344#64)).toNat = f)
    (k1 : X.getMem (top + 18446744073709551200#64) = M.getMem (top + 18446744073709551200#64))
    (k2 : X.getMem (top + 18446744073709551360#64) = M.getMem (top + 18446744073709551360#64)) :
    (X.getMem (top + 18446744073709551200#64)).toNat = n ∧ (vecLen X (top + 18446744073709551344#64)).toNat = f := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  simp only [BitVec.reduceAdd] at lX lM
  rw [lX, k1, k2, ← lM]
  exact ⟨hw, hr⟩

/-- **`glued`'s length bound kept** by a memory agreeing on its length word (`sp + 0x158`). -/
theorem glen_keep {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (h : GLen top regs lv M)
    (k : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64)) :
    GLen top regs lv X := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at lX lM
  unfold GLen at h ⊢
  rw [lX, k, ← lM]
  exact h

/-- **A non-final level leaves at least `6` variables**: the next level's fold is `4`, and `fold_sum` at it. -/
theorem mu_six {L lv : Nat} (hl : lv + 1 < (foldsOf L).length) (h16 : 16 ≤ L) : aOf L lv + FOf L lv + 6 ≤ L := by
  have h := fold_sum hl h16
  have e1 : aOf L (lv + 1) = aOf L lv + FOf L lv := by
    rw [aOf, List.sum_take_succ _ _ (by omega)]; simp [aOf, FOf, show lv < (foldsOf L).length by omega]
  have e2 : FOf L (lv + 1) = 4 := by
    simp only [foldsOf, List.length_cons, List.length_replicate] at hl
    simp [FOf, foldsOf, show lv < (L - 12) / 4 + 1 by omega]
  omega

private theorem qs_pos_window : ∀ L < 31, ∀ r < 5,
    ((Model.whirQueriesRust L r).getD []).all (fun q => decide (0 < q ∧ q < 2 ^ 64)) = true := by
  decide +kernel

/-- **`whir_queries`' counts are positive words.** -/
theorem qs_bound {L r : Nat} {qs : List Nat} (hq : Model.whirQueriesRust L r = some qs) :
    ∀ q ∈ qs, 0 < q ∧ q < 2 ^ 64 := by
  have hadm := (DeriveConfigW.of_queries hq).2.2
  have hb := qs_pos_window L (by omega) r (by omega)
  rw [hq] at hb
  simpa only [Option.getD_some, List.all_eq_true, decide_eq_true_eq] using hb

/-- **Every level samples at least one query**: `whir_queries`' counts are positive. -/
theorem q_pos {env : Env} {regs : Reg → Word} {lv : Nat} {qp ql : Word}
    (hQ : DeriveConfigT.QueriesOk env (regs .x11).toNat (regs .x12).toNat qp ql)
    (hl : lv < (foldsOf (LOf regs)).length) : 0 < qOf regs lv := by
  obtain ⟨qs, hq, -, -⟩ := hQ
  have hlq : lv < qs.length := by rw [(DeriveConfigW.of_queries hq).2.1]; exact hl
  simp only [qOf, qsOf, hq, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlq]
  exact (qs_bound hq _ (List.getElem_mem hlq)).1

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word `a` that `read_ood` writes (`ha`) lies in the slot `sp + 0x1e8` or the transcript. -/
local macro "roo" : tactic => `(tactic| (
  simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    InRange, Layouts.ResultVecEE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret1_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

set_option rv_sym.heap true in
/-- **The OOD point with no abort** (steps 285 to 295): the coefficients spilled, `next_scalars`' `Err` to the exit,
    `read_ood(mu)` with `mu ≥ 6` and `roN mu` of heap. -/
theorem ro_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need) (hro : RoW env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hnf : lv + 1 < (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N4B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N3B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hV⟩, hRB, hg, hF, hsub, hGL⟩, hmu, hx9, hrl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hQ := hN.lv.w.2.2.2.2.2.2.2.1
  have hmu6 := mu_six hnf (DeriveConfigW.adm hQ).1
  have hbR : (env.next M).toNat + roN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (roN (muOf regs lv) + kS regs m lv) ≤ _ at hb
    generalize kS regs m lv = P at hb
    generalize roN (muOf regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 (And.intro hV
    (And.intro hRB (And.intro hg (And.intro hF (And.intro hsub (And.intro hmu
    (And.intro hx9 (And.intro hrl hGL)))))))))))))
  clear hN hRd h26 h22 h27 hV hRB hg hF hsub hmu hx9 hrl hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 592] with [hL, hlim] using [hro]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hRB, hg, hF, hsub, hmu, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709551072#64) (v := M.getMem (top + 18446744073709551408#64)) hN
      hRd hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551064#64) (v := M.getMem (top + 18446744073709551416#64)) n1
      r1 hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    have k200 : ((M.setMem (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551408#64))).setMem
        (top + 18446744073709551064#64) (M.getMem (top + 18446744073709551416#64))).getMem
          (top + 18446744073709551200#64) = M.getMem (top + 18446744073709551200#64) := by
      rw [getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  · exact hexit _ _ ⟨rfl, n2.lv.base⟩
  · have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 552 ∨ top.toNat ≤ x.toNat →
        ((M.setMem (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551064#64) (M.getMem (top + 18446744073709551416#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact hg
  · exact sp_base n2.lv.base hP.down hre hnx (by omega) hCB.sp
  · unfold Fits
    rw [roN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu), x2,
      x1]
    exact hbR
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    intro h0
    rw [h0] at hmu
    change 0 = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) at hmu
    change aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv + 6 ≤ (regs .x11).toNat at hmu6
    omega
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n2 r2 hO0 hlim htr hrt hret1_14 hret1_34 hret1_15 (fun a ha => by roo)
    keep1_1 hT1 hret1_29
  have hF2 : env.Frame top Tactic.F M ((M.setMem (top + 18446744073709551072#64)
      (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551064#64)
      (M.getMem (top + 18446744073709551416#64))) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB2 := rb_keep_nx (k' := kR regs m lv) hRB hN.lv.g.1 (Nat.le_of_eq (by rw [x2, x1]))
    (Nat.le_of_eq (by rw [x2, x1])) (folds_frame hRB.2.2 hF2 fun _ h => h.elim) (fun c h1 h2 h3 => by
      rw [getMem_setMem_off (by rintro rfl; exact h3 (by decide)),
        getMem_setMem_off (by rintro rfl; exact h3 (by decide))])
    (buf_frame hN.lv.g.1 hF2 fun _ h => h.elim)
  have k98 : m1.getMem (top + 18446744073709551064#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have ka0 : m1.getMem (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have kpc : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551248#64 ∨ c = 18446744073709551272#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, -, -, le1⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m1
  simp only [BitVec.reduceAdd] at pe le le1
  have hWR := wr_keep hmu hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kpc _ (.inl rfl)) (kpc _ (.inr (.inl rfl)))
    (kpc _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, hret1_30⟩, ?_,
    by rw [k98]; exact hF hc, fun h => ⟨hret1_31 h, by rw [← le1, hret1_32 h]; exact hmu⟩,
    sub_keep hsub (kpc _ (.inr (.inr (.inr (.inl rfl))))) (kpc _ (.inr (.inr (.inr (.inr rfl))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩
  · have hsl := sl_of_vecT (by omega) (hV hc) hnM
    rw [pe, le] at hsl
    unfold HS
    rw [k98, ka0]
    exact hsl
  · refine rb_frame hRB2 n2.lv.g.1 hret1_14 (fun a ha => ?_) ?_ h704 fun a h1 _ h3 =>
      rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
    · have hb := hret1_33
      rw [roN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)] at hb
      rw [x2, x1]
      change _ ≤ _ + (roN (muOf regs lv) + kS regs m lv)
      generalize kS regs m lv = P
      generalize roN (muOf regs lv) = S at hb ⊢
      omega
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
  · rw [k98, ka0, ← pe, ← le]
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV hc
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    have hn1 := hret1_14.1
    rw [x2, x1] at hn1
    rcases hb with hb | ⟨-, hb, -⟩
    · left; omega
    · right; unfold Env.Live at hb; omega

set_option rv_sym.heap true in
/-- **The OOD answer spilled with no abort** (steps 296 to 309): `read_ood`'s `Err` to the exit, the four spills,
    `grind_check(17)` (the tag from `read_ood`), its `Err` to the exit. -/
theorem gc1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need) (hgc : GcW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N5B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N4B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hV⟩, hRB, hF, hU, hsub, hlive, hGL⟩,
    hw, hx9, hrl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hV (And.intro hS (And.intro hRB (And.intro hF (And.intro hU
    (And.intro hsub (And.intro hlive (And.intro hw (And.intro hx9 (And.intro hrl hGL)))))))))))))))
  clear hN hRd h26 h22 h27 hV hS hRB hF hU hsub hlive hw hx9 hrl hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 620] with [hL, hlim] using [hgc]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hS, hRB, hF, hU, hsub, hlive, hw, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550992#64) (v := M.getMem (top + 18446744073709551408#64)) hN
      hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551000#64) (v := M.getMem (top + 18446744073709551416#64)) n1
      r1 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n3, r3, x3⟩ := nm_st (c := 18446744073709550984#64) (v := M.getMem (top + 18446744073709551424#64)) n2
      r2 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n4, r4, x4⟩ := nm_st (c := 18446744073709550976#64) (v := M.getMem (top + 18446744073709551432#64)) n3
      r3 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  · have e4 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 640 ∨ top.toNat ≤ x.toNat →
        ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
          (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
          (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e4 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e4 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e4 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact (hU hc).1
  · exact sp_base n4.lv.base hP.down hre hnx (by omega) hCB.sp
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hgo : ∀ a, GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s17.hi (top + 18446744073709550912#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13)
      (M.getMem (top + 18446744073709551408#64)) (R Reg.x15) (R Reg.x16) (R Reg.x17) (regs Reg.x10)
      (18446744073709551615#64) (M.getMem (top + 18446744073709551400#64)) (R Reg.x21) (R Reg.x22) (R Reg.x23)
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      Reg.x1 (L.base + 1240#64))
      ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
        (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
        (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
        (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) a →
      InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    have o2' := o2
    simp only [Layouts.Transcript.byteSize] at o2'
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n4 r4 hO0 hlim htr hrt hret1_14 hret1_32 hret1_15
    (fun a ha => .inr (hgo a ha)) keep1_1 hT1 hret1_29
  have hv := hV hc
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hos := own_of_vecT (top := top) hv hnM
  rw [pe, le] at hos
  have k50 : m1.getMem (top + 18446744073709550992#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have k58 : m1.getMem (top + 18446744073709551000#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      MachineState.getMem_setMem_eq]
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709551248#64 ∨ c = 18446744073709551272#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  have hn4 : env.next ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
      (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
      (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
      (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) = env.next M := by
    rw [x4, x3, x2, x1]
  have hF4 : env.Frame top Tactic.F M ((((M.setMem (top + 18446744073709550992#64)
      (M.getMem (top + 18446744073709551408#64))).setMem
      (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
      (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
      (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB4 := rb_frame (k' := kS regs m lv) hRB hN.lv.g.1 hF4 (fun _ h => h.elim) (Nat.le_of_eq (by rw [hn4]))
    h704 fun a h1 _ _ => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rwa [hn4] at this
  have hWR := wr_keep hw hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_⟩,
    rb_frame hRB4 n4.lv.g.1 hret1_14 (fun a ha => by have := hgo a ha; unfold InRange at this; omega)
      (by rw [hn4]; have := hret1_31; omega) h704 fun a h1 _ _ =>
        rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
          have := hgo a ha; unfold InRange at this; omega,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF, by rw [k58]; exact (hU hc).2,
    sub_keep hsub (kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (kw _ (.inr (.inr (.inr (.inr (.inr (.inr
      rfl))))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP
    rw [k50, k58]
    refine ownSlice_mono hos ?_
    have := hret1_14.1
    rw [x4, x3, x2, x1] at this
    exact this
  · rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr (by omega)

set_option hygiene false in
/-- A word `a` that `sample_queries` writes (`ha`) lies in the slot `sp + 0x1e8` or the transcript. -/
local macro "sqo" : tactic => `(tactic| (
  simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    InRange, Layouts.ResultVecU64.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret2_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

set_option rv_sym.heap true in
/-- **The queries sampled with no abort** (steps 310 to 324): `grind_check`'s `Err` to the exit, the spill, the
    bound check (passed: `lv` is below the queries' count), the count `q`, `sample_queries(q)` with `sqN q` of heap. -/
theorem sq_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SqW env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N6B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N5B env ret top regs m fp N0 lv R X ∧
        (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP⟩, hRB, hF, hmu, hsub, hlive, hGL⟩,
    hw, hx9, hrl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hRB (And.intro hF (And.intro hmu
    (And.intro hsub (And.intro hlive (And.intro hw (And.intro hx9 (And.intro hrl hGL)))))))))))))))
  clear hN hRd h26 h22 h27 hS hOP hRB hF hmu hsub hlive hw hx9 hrl hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4
  rv_symT hp stop [1250, 650] with [hL, hlim] using [hsq, hpb]
  all_goals rw [hw8] at *
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hRB, hF, hmu, hsub, hlive, hw, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  · intro _ _ _ _ _ _
    exfalso
    obtain ⟨h152, hlv, hqc, -⟩ := hN.lv.w
    rw [h152, hqc] at hc
    rw [← hc, BitVec.toNat_ofNat] at hlv
    omega
  all_goals
    obtain ⟨-, hlv, hqc, -, -, -, -, ⟨qs, hqs, hql, hd⟩, -⟩ := hN.lv.w
    have hlt : lv < (qs.map (BitVec.ofNat 64)).length := by
      rw [List.length_map]; rw [← hqc, hql] at hlv; simp only [BitVec.toNat_ofNat] at hlv; omega
    have hq := hW.data_ok _ (hd lv hlt)
    have hqw : ((M.setMem (top + 18446744073709550968#64) (R Reg.x20)).getMem
        (M.getMem (top + 18446744073709551104#64) + M.getMem (top + 18446744073709551056#64))).toNat =
          qOf regs lv := by
      rw [hRd.1, Spec.Whir.DataWords.getMem hd (env.static_setMem_stack hs0 (by tn)) hlt, List.getElem_map]
      rw [List.length_map] at hlt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (qs_bound hqs _ (List.getElem_mem hlt)).2]
      simp only [qOf, qsOf, hqs, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  · rw [hRd.1]; exact hq.1
  · rw [hRd.1]; exact hq.2
  · have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 648 ∨ top.toNat ≤ x.toNat →
        (M.setMem (top + 18446744073709550968#64) (R Reg.x20)).getMem x = M.getMem x :=
      fun x hx => by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e1 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e1 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e1 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)]
    have hb := xb_fit hRB.2.2
    change _ + (sqN (qOf regs lv) + kP regs m lv) ≤ _ at hb
    generalize kP regs m lv = P at hb
    generalize sqN (qOf regs lv) = S at hb ⊢
    omega
  · obtain ⟨n1, -, -⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
      (by decide) (.inl (by decide)) (by decide) (by decide)
    exact sp_base n1.lv.base hP.down hre hnx (by omega) hCB.sp
  obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have hT2 : TranscriptAtT env m2 (regs .x10) :=
    ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n1 r1 hO0 hlim htr hrt hret2_14 hret2_33 hret2_15 (fun a ha => by sqo)
    keep2_1 hT2 hret2_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have hF1 : env.Frame top Tactic.F M (M.setMem (top + 18446744073709550968#64) (R Reg.x20)) :=
    fr_store (Env.Frame.refl hnM) (by tn) (by tn)
  have hRB1 := rb_frame (k' := kS regs m lv) hRB hN.lv.g.1 hF1 (fun _ h => h.elim) (Nat.le_of_eq (by rw [x1]))
    h704 fun a h1 _ _ => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by have := hret2_14.1; rwa [x1] at this
  obtain ⟨-, -, -, -, le2⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m2
  simp only [BitVec.reduceAdd] at le2
  have hq0 := q_pos hN.lv.w.2.2.2.2.2.2.2.1 (xl_get hRB.1).2.2.1
  have hWR := wr_keep hw hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_, fun h => (hret2_30 h).1⟩,
    ?_, by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu,
    fun h => ⟨hret2_31 (by rw [hqw]; omega) h, by rw [← le2, (hret2_30 h).2]; exact hqw⟩,
    sub_keep hsub (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
      (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact ownSlice_mono hOP hn2
  · refine rb_frame hRB1 n1.lv.g.1 hret2_14 (fun a ha => ?_) ?_ h704 fun a h1 _ h3 =>
      rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
    · have hb := hret2_32
      rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)] at hb
      rw [x1]
      change _ ≤ _ + (sqN (qOf regs lv) + kP regs m lv)
      generalize kP regs m lv = P
      generalize sqN (qOf regs lv) = S at hb ⊢
      omega
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
  · rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr (by omega)

end Rv64mc.Proof.Whir.VerifyWhirB
