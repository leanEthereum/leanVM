/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidO

  The query's lanes and its end in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template
  steps 418 to 515, `VerifyWhirT.er_ok`'s, `fr_ok`'s, `lo_ok`'s, `hs_ok`'s, `rs_ok`'s, `cp_ok`'s, `cl_loop`'s and
  `ex_ok`'s). `RB` moves through the body by `IT` (`rb_it`: the level's frame words lie outside `QW`, the folds below
  `N0`, which lies below the query's start `NEXT` (`n0_it`), and `glued`'s buffer is live there); the values and the
  rows move to the next query's start the same way (`vf_it`, `rows_it`). Above level `0`, `ext_row` (`ErW`) spends
  `erBudget` of `loN W` and returns `W / 2 = 2^F` lanes; at level `0`, `alloc` (`AlW`) spends `16 W + 7` and
  `reserve` (`RsW`) the rest of `loN W`, the copy giving `W = 2^F` lanes. `fold_row` (`FrW`) and `E::mul` (`MulW`)
  keep `NEXT`.

  ## Main definitions

  * `ErW`, `FrW`, `RsW`

  ## Main results

  * `n0_it`, `rb_it`, `vf_it`, `glen_it`, `rows_it`
  * `er_okB`, `fr_okB`, `lo_okB`, `hs_okB`, `rs_okB`, `cp_okB`, `cl_loopB`, `ex_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs
import Rv64mc.Proof.Whir.ExtRowB
import Rv64mc.Proof.Whir.FoldRowB
import Rv64mc.Proof.Whir.RingCoefficientsB.Parts
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD WK QH QE A3 A5 L1 L1b L2 LL LE it_call it_st it_heap it_hdr qd_keep
  row_sw row_out sl_of_vecT add_step hdr_vecT vecT_of3)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `ext_row` with no abort and its heap use (`BoolB2a.extRowW`'s form). -/
def ErW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ExtRowB.PreB env)
    (fun regs m r' m' => ExtRowT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ExtRowB.erBudget regs m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `RB`, the values and the rows through an iteration -/

/-- **`N0` below the query's start `NEXT`**: the rounds' buffer, of `F ≥ 4` elements, lies at or above `N0` and is
    live at `X0`. -/
theorem n0_it {env : Env} {ret top fp wp : Word} {regs : Reg → Word} {m X0 M : MachineState} {N0 lv a k j nw : Nat}
    (h : RB env top regs fp N0 lv a k M) (hD : QD env ret top regs m lv j nw wp X0)
    (hI : IT env ret top regs m X0 M) : N0 ≤ (env.next X0).toNat := by
  obtain ⟨-, -, c3, c4, c5, -, -⟩ := xl_get h.1
  obtain ⟨cR, pR, -⟩ := it_hdr hI (c := 18446744073709551344#64) (by decide) (by decide)
    (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
  have hF := (folds_le (LOf regs) lv c3).1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hD.2.2.2.2.2.2.2.1.lv.rV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  unfold FreshN at c5
  rw [cR, pR] at c5
  rw [cR] at c4
  rcases c5 with h0 | h0
  · rw [h0, show (0#64 : Word).toNat = 0 from rfl] at c4; omega
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb; omega

/-- **`RB` through an iteration**: from `M` to `X`, both related to the query's start `X0` by `IT`, `NEXT` no lower,
    the budget spent at most what `NEXT` rose. -/
theorem rb_it {env : Env} {ret top fp wp : Word} {regs : Reg → Word} {m X0 M X : MachineState}
    {N0 lv a k k' j nw : Nat} (h : RB env top regs fp N0 lv a k M) (hD : QD env ret top regs m lv j nw wp X0)
    (hIM : IT env ret top regs m X0 M) (hIX : IT env ret top regs m X0 X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k) :
    RB env top regs fp N0 lv a k' X := by
  have hN := n0_it h hD hIM
  have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 =>
    (hIX.2.2.2.2 c h1 h2).trans (hIM.2.2.2.2 c h1 h2).symm
  have kb : ∀ b : Word, b.toNat < (env.next X0).toNat → X.getMem b = M.getMem b := fun b hb =>
    (hIX.2.2.2.1 b hb).trans (hIM.2.2.2.1 b hb).symm
  obtain ⟨hl, ha, hx⟩ := h
  obtain ⟨hfp, -⟩ := xb_n0 hx
  have hG := (qd_keep hD hIM).2.2.2.2.2.2.2.1.lv.g.1
  obtain ⟨-, ⟨-, -, hb0, -⟩, -⟩ := hD.2.2.2.2.2.2.2.1.lv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb0
  obtain ⟨cG, pG, -⟩ := it_hdr hIM (c := 18446744073709551320#64) (by decide) (by decide)
    (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lX lM
  have hlay := env.layout
  refine ⟨xl_keep hl fun c hc => kw c ?_ ?_, by rw [lX, kw _ (by decide) (by decide), ← lM]; exact ha,
    xb_keep hx hG hn hb (Nat.le_refl _) (fun i hi => kb _ ?_) (fun c hc => kw c ?_ ?_) (fun b h1 h2 => kb b ?_)⟩
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · have := (env.next X0).isLt
    rw [toNat_add_ofNat (by omega)]; omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [pG] at h1 h2; rw [cG] at h2
    rcases hb0 with hb0 | ⟨-, hb0, -⟩
    · rw [hb0] at h2; omega
    · unfold Env.Live at hb0; omega

/-- **The values carried** from the query's start to any memory `IT` relates to it. -/
theorem vf_it {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState} {lv : Nat}
    (h : VF env top regs lv X0) (hI : IT env ret top regs m X0 X) : VF env top regs lv X := by
  have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c) := hI.2.2.2.2
  have hn := hI.2.2.1
  obtain ⟨-, -, -, -, a1⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
  obtain ⟨-, -, -, -, a2⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
  obtain ⟨-, -, -, -, a3⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, b1⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X0
  obtain ⟨-, -, -, -, b2⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X0
  obtain ⟨-, -, -, -, b3⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X0
  simp only [BitVec.reduceAdd] at a1 a2 a3 b1 b2 b3
  unfold VF at h ⊢
  rw [a1, a2, a3, kw 18446744073709551064#64 (by decide) (by decide), kw 18446744073709551072#64 (by decide)
    (by decide), kw 18446744073709551000#64 (by decide) (by decide), kw 18446744073709550928#64 (by decide)
    (by decide), kw 18446744073709550936#64 (by decide) (by decide), kw 18446744073709551504#64 (by decide)
    (by decide), kw 18446744073709551496#64 (by decide) (by decide), kw 18446744073709551248#64 (by decide)
    (by decide), kw 18446744073709551272#64 (by decide) (by decide), kw 18446744073709551360#64 (by decide)
    (by decide), kw 18446744073709551200#64 (by decide) (by decide), ← b1, ← b2, ← b3]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := h
  exact ⟨v1, v2.imp_right (fun h => by omega), v3, v4, v5.imp_right (fun h => by omega), v6,
    v7.imp_right (fun h => by omega), v8, v9, v10, v11⟩

/-- **`glued`'s length carried** from `M` to `X`, both related to the query's start by `IT`: its word is not in
    `QW`. -/
theorem glen_it {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 M X : MachineState} {lv : Nat}
    (h : GLen top regs lv M) (hIM : IT env ret top regs m X0 M) (hIX : IT env ret top regs m X0 X) :
    GLen top regs lv X := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at lX lM
  unfold GLen at h ⊢
  rw [lX, (hIX.2.2.2.2 _ (by decide) (by decide)).trans (hIM.2.2.2.2 _ (by decide) (by decide)).symm, ← lM]
  exact h

/-- **The rows carried** from the query's start to any memory `IT` relates to it: their lengths lie in `WK`'s live
    block. -/
theorem rows_it {env : Env} {ret top wp : Word} {regs : Reg → Word} {m X0 X : MachineState} {lv nw : Nat}
    (h : RowsW regs lv X0 wp nw) (hw : WK env X0 wp nw) (hI : IT env ret top regs m X0 X) :
    RowsW regs lv X wp nw := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [hI.2.2.2.1 _ ?_]
  · exact h.2 i hi
  rcases hw.1 with h0 | ⟨a2, -, a3⟩
  · omega
  unfold Env.Live at a3
  have hw := a2.lt
  have es : (wp + BitVec.ofNat 64 (16 * i)).toNat = wp.toNat + 16 * i := toNat_add_ofNat (by omega)
  have es8 : (wp + BitVec.ofNat 64 (16 * i) + 8#64).toNat = wp.toNat + 16 * i + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), es]
  rw [es8]; omega

/-! ## Above level `0`: `ext_row` -/

set_option rv_sym.heap true in
/-- **`ext_row` with no abort** (steps 418 to 431) of the opened row `j` into `sp + 0x228`, above level `0`: its
    `W / 2 = 2^F` lanes. -/
theorem er_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (her : ErW env p L.extRow.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} (hlv : lv ≠ 0)
    (hok : ∀ R X, A5B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩, hRB, hg, hVF, hRW, hGL⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsw := row_sw hD.2.2.2.2.2.2.1 hjw hI.2.2.1
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)) ≤
      env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  have hR := And.intro h2 (And.intro h25 h23)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW hGL)))))))))))
  clear hD hI h26 h22 h9 h18 h27 hRB hg hVF hRW hGL
  rv_symT hp stop [990] with [hL, hlim] using [her]
  · unfold ExtRowB.erBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, hRB, hg, hVF, hRW, hGL⟩ := hX.down
  have hlay := env.layout
  have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R Reg.x0) L.s26.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551464#64) (X0.getMem (wp + BitVec.ofNat 64 (16 * j)))
      (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
      (R Reg.x18) (R Reg.x19) (R Reg.x20) (R Reg.x21) (R Reg.x22) (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64))
      (R Reg.x24) (X0.getMem (wp + BitVec.ofNat 64 (16 * j))) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29)
      (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1696#64)) (X.setMem (top + 18446744073709551088#64) (R Reg.x8)) a →
      top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e464] at ha
    omega
  have I1 : IT env ret top regs m X0 m1 :=
    it_call (it_st hI hO0 hlim (by decide) (by decide)) hO0 hlim hret1_14 hret1_25 hret1_15
      (fun a ha => .inl (by have := hout a ha; unfold QW; omega)) keep1_1
  have hn1 : (env.next X).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1; rwa [Env.next_setMem_stack (by tn)] at this
  have hb1 := hret1_24
  unfold ExtRowB.erBudget at hb1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb1
  rw [hW0] at hb1
  have R1 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I1 hn1 (by
    show _ ≤ _ + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1))
    unfold loN
    generalize leafN lv (FOf (LOf regs) lv) = W at hb1 ⊢
    generalize kJ regs m lv (j + 1) = K
    omega)
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by have := hout _ ho; omega,
      get_slot_hi (by decide) (by omega) htr]
    exact hg
  have hl2 : (vecLen m1 (top + 18446744073709551464#64)).toNat = 2 ^ FOf (LOf regs) lv := by
    rw [hret1_22, hW0]
    unfold leafN
    simp only [hlv, ↓reduceIte]
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  refine hok _ _ ⟨⟨rfl, rfl, h9, h18, h27, h26, h22, h26, hjw, hjg, hD, I1,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩,
    ⟨R1, gr, hVF, hRW, glen_it hGL hI I1⟩, hl2⟩
  have := hI.2.2.1
  rcases hret1_23 with h | h
  · exact .inl h
  · exact .inr (by omega)

/-- `fold_row` with no abort, keeping `NEXT` (`BoolB0.foldRowW`'s form). -/
def FrW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FoldRowB.PreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Whir.FoldRow.Out

-- `VerifyWhirT.fr_ok`'s run with `fold_row`'s two no-abort facts left to close and `RB` carried.
set_option maxHeartbeats 430000 in
set_option rv_sym.heap true in
/-- **The query's end with no abort** (steps 495 to 515): `fold_row` of the `2^F` lanes, `E::mul`, the back edge
    to query `j + 1`'s head, its start the memory reached, or past the loop. -/
theorem fr_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needM : Nat} (hnF : 704 + needF ≤ need) (hnM : 704 + needM ≤ need)
    (hfr : FrW env p L.foldRow.idx needF) (hmu : RingCoefficientsB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hqe : ∀ R X, QEB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩)
    (hnx : ∀ R X, QHB env ret top regs m fp N0 lv (j + 1) nw wp R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A5B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h19, h9, h18, h27, h26, h22, h12, hjw, hjg, hD, hI, hV, hF⟩,
    ⟨hRB, hg, hVF, hRW, hGL⟩, hlen⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hrs := sl_of_vecT (by omega) hD.2.2.2.2.2.2.2.1.lv.rV (le_trans hI.2.2.1 hnM)
  have hlr : (vecLen X (top + 18446744073709551464#64)).toNat = 2 ^ (vecLen X0 (top + 18446744073709551344#64)).toNat
    := by rw [hlen, hVF.2.2.2.2.2.2.2.2.2.1]
  have hpl : (vecLen X0 (top + 18446744073709551344#64)).toNat = 0 ∨
      Runtime.WinB.Placed env X (vecPtr X0 (top + 18446744073709551344#64))
        (32 * (vecLen X0 (top + 18446744073709551344#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hD.2.2.2.2.2.2.2.1.lv.rV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    have := hI.2.2.1
    rcases hb with hb | ⟨-, hb, -⟩
    · left; rw [hb] at hl; omega
    · right; left; unfold Env.Live at hb; omega
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 (And.intro h27 (And.intro h22 h12)))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro hF (And.intro hRB (And.intro hg
    (And.intro hVF (And.intro hRW hGL))))))))
  clear hD hI h26 hF hRB hg hVF hRW hGL
  rv_symT hp stop [748, 1036] with [hL, hlim] using [hfr, hmu]
  all_goals try
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    first | exact hV.2.2 | exact hrs | exact hlr | exact hpl
  all_goals
    obtain ⟨hD, hI, h26, hF, hRB, hg, hVF, hRW, hGL⟩ := hX.down
    have hlay := env.layout
    have I1 := it_call hI hO0 hlim hret1_14 hret1_17 hret1_15 (fun a ha => .inr (row_out hV hF (by
      simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.E.byteSize] using ha))) keep1_1
    have I2 := it_call I1 hO0 hlim hret2_14 hret2_19 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hD2 := qd_keep hD I2
    have hn2 : (env.next X).toNat ≤ (env.next m2).toNat := le_trans hret1_14.1 hret2_14.1
    have R2 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I2 hn2 (by omega)
    have gr : Ground m2 (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn)), keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by
        have := row_out hV hF (by
          simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.E.byteSize] using ho)
        omega]
      exact hg
    have hVF2 := vf_it hVF I2
  · obtain ⟨d1, d2, d3, d4, d5, d6, hK, hQ⟩ := hD2
    obtain ⟨-, pR, lR⟩ := it_hdr I2 (c := 18446744073709551344#64) (by decide) (by decide)
      (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
    have k936 := I2.2.2.2.2 18446744073709550936#64 (by decide) (by decide)
    have k1496 := I2.2.2.2.2 18446744073709551496#64 (by decide) (by decide)
    have k1008 := I1.2.2.2.2 18446744073709551008#64 (by decide) (by decide)
    have k928 := I2.2.2.2.2 18446744073709550928#64 (by decide) (by decide)
    have k1504 := I2.2.2.2.2 18446744073709551504#64 (by decide) (by decide)
    have hne : j + 1 ≠ (m2.getMem (top + 18446744073709550928#64)).toNat := fun he => hc (by
      rw [k1008, hD.2.2.2.1, ← k928, ← he, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_step])
    refine hnx _ _ ⟨⟨rfl, rfl, by rw [pR]; exact h26, lR.symm, ?_, ?_, ?_, by omega, by omega,
      by rw [k1504]; omega, d4, d5, d6, hK, hQ⟩, R2, gr, hVF2, rows_it hRW hD.2.2.2.2.2.2.1 I2,
      glen_it hGL hI I2⟩
    · rw [k936, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_step]; rfl
    · rw [← add_step]; rfl
    · rw [k1496, ← add_step]; rfl
  · exact hqe _ _ ⟨⟨rfl, rfl, hD2.2.2.2.2.2.2.2⟩, rb_mono R2 (Nat.le_add_left _ _), gr, hVF2,
    glen_it hGL hI I2⟩

/-! ## Level `0`: the collection -/

/-- `Vec<E>::reserve` with no abort and its heap use (`BoolB1a.reserveEW`'s form). -/
def RsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Runtime.ReserveB.ReserveSpecBW env 8 16 p i need

/-- The leaf words are at most `2^7`. -/
theorem leaf_le {lv F : Nat} (h : F ≤ 6) : leafN lv F ≤ 128 := by
  unfold leafN
  split
  · exact (Nat.pow_le_pow_right (by decide) h).trans (by decide)
  · exact (Nat.pow_le_pow_right (by decide) (by omega : F + 1 ≤ 7)).trans (by decide)

/-- There is a leaf word. -/
theorem leaf_pos {lv F : Nat} : 0 < leafN lv F := by
  unfold leafN
  split <;> exact Nat.two_pow_pos _

/-- `16 w` for `w ≤ 2^7`. -/
theorem shl4 (w : Word) (h : w.toNat ≤ 128) : (w <<< 4).toNat = 16 * w.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The capacity check passes for `w ≤ 2^7`: `16 w` neither overflows nor passes `isize::MAX` rounded down. -/
theorem cap_ok (w : Word) (h : w.toNat ≤ 128) :
    (BinOp.ult.eval 0#64 (w >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (w <<< 4)) = 0#64 := by
  have h1 : ¬ (0#64 : Word).ult (w >>> 60) := by
    simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show w.toNat / 2 ^ 60 ≤ 0
    omega
  have h2 : ¬ (9223372036854775800#64 : Word).ult (w <<< 4) := by
    simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt]
    rw [shl4 w h]
    show 16 * w.toNat ≤ 9223372036854775800
    omega
  unfold BinOp.eval
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **The allocation with no abort** (steps 432 to 447): `16 W` bytes, below `2^63` and with room, so neither
    `handle_error` is reached. -/
theorem lo_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, L1B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩, hRB, hg, hVF, hRW, hGL⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have ha8 : X.getMem (top + 18446744073709551080#64) = 9223372036854775800#64 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]
    exact hD.2.2.2.2.2.2.2.1.lv.w.2.2.2.2.2.2.2.2.2.2.2.2
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)) ≤
      env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  have hWle : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≤ 128 :=
    hW0 ▸ leaf_le (folds_le _ lv (xl_get hRB.1).2.2.1).2
  have hR := And.intro h2 (And.intro h23 ha8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW hGL))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 hRB hg hVF hRW hGL
  rv_symT hp stop [896] with [hL, hlim] using [hal, hhe]
  · intro _ _ _ _ _ _; exfalso; rw [ha8] at hc; exact hc (cap_ok _ hWle)
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, hRB, hg, hVF, hRW, hGL⟩ := hX.down
    have hlay := env.layout
    have e4 := shl4 _ hWle
  · exfalso
    have h0 := congrArg BitVec.toNat hc
    rw [e4, show (0#64 : Word).toNat = 0 from rfl, hW0] at h0
    exact absurd (by omega : leafN lv (FOf (LOf regs) lv) = 0) (Nat.pos_iff_ne_zero.1 leaf_pos)
  · rw [e4]; omega
  · unfold Runtime.AllocB.allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [e4, hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  · intro _ _ _ _ _ _; exfalso
    have := hret2_16
    rw [hc, show (0#64 : Word).toNat = 0 from rfl] at this
    have := hW.next_ge
    omega
  · have := hI.2.2.1
    have I1 := it_call hI hO0 hlim hret2_14 hret2_20 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hb2 := hret2_19
    unfold Runtime.AllocB.allocBudget at hb2
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb2
    rw [e4, hW0] at hb2
    have R1 := rb_it (k' := loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) hRB hD hI I1 hret2_14.1 (by
        show _ ≤ _ + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1))
        unfold loN
        generalize leafN lv (FOf (LOf regs) lv) = W at hb2 ⊢
        generalize kJ regs m lv (j + 1) = K
        omega)
    have gr : Ground m2 (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn))]
      exact hg
    refine hok _ _ ⟨⟨rfl, h9, h18, h27, h25, rfl, h26, h22, hjw, hjg, hD, I1, ?_, .inr ⟨rfl, ?_, ?_, ?_⟩⟩, R1,
      gr, hVF, hRW, glen_it hGL hI I1⟩
    all_goals simp only [Tactic.rf]
    all_goals omega

set_option rv_sym.heap true in
/-- **The header** (steps 448 to 453) at `sp + 0x1e8`, the pointer also spilled at `sp + 0x8`. -/
theorem hs_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, L1bB env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hcase⟩, hRB, hg, hVF, hRW, hGL⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 (And.intro hcase (And.intro hRB (And.intro hg
    (And.intro hVF (And.intro hRW hGL)))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcase hRB hg hVF hRW hGL
  rv_symT hp stop [908] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcase, hRB, hg, hVF, hRW, hGL⟩ := hX.down
  have hlay := env.layout
  have I1 := it_st (c := 18446744073709551400#64) (v := R .x11) hI hO0 hlim (by decide) (by decide)
  have I2 := it_st (c := 18446744073709550920#64) (v := R .x10) I1 hO0 hlim (by decide) (by decide)
  have I3 := it_st (c := 18446744073709551408#64) (v := R .x10) I2 hO0 hlim (by decide) (by decide)
  have I4 := it_st (c := 18446744073709551416#64) (v := 0#64) I3 hO0 hlim (by decide) (by decide)
  gen_mem
  rw [hXe] at I4
  have hnx : env.next X = env.next M := by
    rw [← hXe]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  have R4 := rb_it hRB hD hI I4 (by rw [hnx]) (by rw [hnx])
  have gr : Ground X (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [← hXe]
    simp (disch := first | decide | assumption) only [get_slot_hi]
    exact hg
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
  simp only [BitVec.reduceAdd] at cX pX lX
  have ec : X.getMem (top + 18446744073709551400#64) = R .x11 := by rw [← hXe]; rd
  have ep : X.getMem (top + 18446744073709551408#64) = R .x10 := by rw [← hXe]; rd
  have el : X.getMem (top + 18446744073709551416#64) = 0#64 := by rw [← hXe]; rd
  have h11 : R .x11 = R .x23 := by
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    · exact h1
  refine hok _ _ ⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I4, h63, ?_, by rw [cX, ec, h11]; rfl,
    by rw [lX, el], ?_⟩, rfl, rfl⟩, R4, gr, hVF, hRW,
    glen_it hGL hI I4⟩
  · refine hdr_vecT hlim hW.top_le (by tn) (by tn) (by tn) ?_ (by rw [cX, ec, h11]; omega)
      (by rw [cX, lX, el]; simp)
    rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, hhi, hal⟩
    · exact .inl (by rw [h1]; rfl)
    · refine .inr ⟨by have := hW.next_ge; have := hI.2.1; omega, ?_, hal⟩
      unfold Env.Live; rw [hnx, h1]; have := hI.2.2.1; omega
  · rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, -⟩
    · exact .inl h1
    · exact .inr hlo

set_option rv_sym.heap true in
/-- **`reserve(len)` with no abort** (steps 454, 455) of the header at `sp + 0x1e8`: the rest of `loN W`. -/
theorem rs_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, L2B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1bB env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, h10, h11⟩,
    hRB, hg, hVF, hRW, hGL⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) ≤ env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  have hWle : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≤ 128 :=
    hW0 ▸ leaf_le (folds_le _ lv (xl_get hRB.1).2.2.1).2
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 (And.intro hcap (And.intro hlen (And.intro hfr
    (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW hGL)))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcap hlen hfr hRB hg hVF hRW hGL
  rv_symT hp stop [912] with [hL, hlim] using [hres]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL⟩ := hX.down
    have hlay := env.layout
    have hl0 : (vecLen X (top + 18446744073709551400#64)).toNat = 0 := by rw [hlen]; rfl
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
    simp only [BitVec.reduceAdd] at cX lX
    rw [← cX, ← lX, hl0, hcap, h23]
    omega
  · unfold Runtime.ReserveB.reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hcap, hl0, h23, hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have I1 : IT env ret top regs m X0 m1 := it_call hI hO0 hlim hret1_14 hret1_27 hret1_15 (fun a ha => .inl (by
    simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
      Runtime.GrowOne.rvPtrAt_eq] at ha
    rcases ha with rfl | rfl
    · rw [e400]; unfold QW; omega
    · rw [BitVec.toNat_add, e400]; simp only [BitVec.toNat_ofNat]; unfold QW; omega)) keep1_1
  have hb1 := hret1_26
  unfold Runtime.ReserveB.reserveBudget at hb1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb1
  rw [hcap, hl0, h23, hW0] at hb1
  have R1 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I1 hret1_14.1 (by
    unfold loN
    generalize leafN lv (FOf (LOf regs) lv) = W at hb1 ⊢
    generalize kJ regs m lv (j + 1) = K
    omega)
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => ?_]
    · exact hg
    simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
      Runtime.GrowOne.rvPtrAt_eq] at ho
    rcases ho with h | h
    · have := congrArg BitVec.toNat h; rw [e400] at this; omega
    · have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, e400] at this; simp only [BitVec.toNat_ofNat] at this; omega
  obtain ⟨c1, p1⟩ := hret1_17 (by rw [hcap, hlen]; simp)
  refine hok _ _ ⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I1, h63,
    ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩, c1.trans hcap, hret1_16.trans hlen,
    by rw [c1, p1]; exact hfr⟩, R1, gr, hVF, hRW, glen_it hGL hI I1⟩

/-! ## Level `0`: the copy -/

set_option rv_sym.heap true in
/-- **The copy's setup** (steps 456 to 471): to the copy loop's head with all `W` words left; the empty row's exit
    is dead (`W > 0`). -/
theorem cp_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hlp : ∀ R X, LLB env ret top regs m fp N0 lv j nw wp X0
      (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L2B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, hRB, hg, hVF,
    hRW, hGL⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hW0 := hRW.2 j hjw
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pV lV
  have hl0 : M.getMem (top + 18446744073709551416#64) = 0#64 := lV ▸ hlen
  have hR := And.intro h2 (And.intro h25 (And.intro h23 hl0))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen (And.intro hfr (And.intro hRB
    (And.intro hg (And.intro hVF (And.intro hRW hGL))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr hRB hg hVF hRW hGL
  rv_symT hp stop [944, 990] with [hlim]
  · exfalso
    have h0 := congrArg BitVec.toNat hc
    rw [hW0, show (0#64 : Word).toNat = 0 from rfl] at h0
    exact absurd h0 (Nat.pos_iff_ne_zero.1 leaf_pos)
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL⟩ := hX.down
  have hlay := env.layout
  have I1 := it_st (c := 18446744073709551088#64) (v := R .x8) hI hO0 hlim (by decide) (by decide)
  have k0 : ∀ c : Word, (c = 18446744073709551400#64 ∨ c = 18446744073709551408#64 ∨
      c = 18446744073709551416#64) →
      (M.setMem (top + 18446744073709551088#64) (R .x8)).getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl) <;> rd
  have hn1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709551088#64) (R .x8))).toNat := by
    rw [Env.next_setMem_stack (by tn)]
  have hV1 := vecT_of3 hV hn1 (k0 _ (.inl rfl)) (k0 _ (.inr (.inl rfl))) (k0 _ (.inr (.inr rfl)))
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, cM1, pM1, lM1⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64
    (M.setMem (top + 18446744073709551088#64) (R .x8))
  simp only [BitVec.reduceAdd] at cM pM lM cM1 pM1 lM1
  have ec : vecCap (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecCap M (top + 18446744073709551400#64) := by rw [cM1, cM, k0 _ (.inl rfl)]
  have ep : vecPtr (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecPtr M (top + 18446744073709551400#64) := by rw [pM1, pM, k0 _ (.inr (.inl rfl))]
  have el : vecLen (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecLen M (top + 18446744073709551400#64) := by rw [lM1, lM, k0 _ (.inr (.inr rfl))]
  have R1 := rb_it hRB hD hI I1 (by rw [Env.next_setMem_stack (by tn)]) (by rw [Env.next_setMem_stack (by tn)])
  have gr : Ground (M.setMem (top + 18446744073709551088#64) (R .x8)) (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [get_slot_hi (by decide) h704 htr]
    exact hg
  obtain ⟨-, -, -, -, -, -, ⟨-, w2⟩, -⟩ := id hD
  have hn0 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≠ 0 := fun h =>
    hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  obtain ⟨-, hrw, hra⟩ := (w2 j hjw).resolve_left hn0
  have hrl := hrw.lt
  have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
    have := hW.nextAddr_ge; unfold InWin at hrw; omega
  rw [h23] at h63 hcap
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hcap] at hb
  obtain ⟨-, hbl, -⟩ := hb.resolve_left hn0
  unfold Env.Live at hbl
  rw [pM] at hbl
  have s3 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat =
      8 * (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine hlp _ _ ⟨⟨rfl, h9, h18, h27, h26, h22, h26, rfl, ?_, rfl, ?_, ?_, Nat.pos_of_ne_zero hn0, Nat.le_refl _,
    hrw, hra, hjw, hjg, hD, I1, h63, hV1, by rw [ec]; exact hcap, by rw [el]; exact hlen,
    by rw [ec, ep]; exact hfr⟩, R1, gr, hVF, hRW, glen_it hGL hI I1⟩
  · show _ = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)
    rw [hl0]; exact VerifyWhirT.cnt_eq _ hc h63
  · show (X0.getMem (wp + BitVec.ofNat 64 (16 * j)) + 18446744073709551608#64 +
      X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat + 8 = _
    rw [BitVec.toNat_add, BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
  · show (M.getMem (top + 18446744073709551408#64) + M.getMem (top + 18446744073709551416#64) <<< 4 +
      8#64).toNat + _ = _
    simp only [Tactic.rf]
    rw [ep, pM, hl0, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    have := hI.1.1.1.2.1
    omega

set_option rv_sym.heap true in
/-- **The copy loop with no abort** (steps 472 to 477): one word copied into the block allocated in this
    iteration, `NEXT` and the ground tag kept, then back to the head or past the loop with the row's length in
    `x23`. -/
theorem cl_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hfin : ∀ R X, LEB env ret top regs m fp N0 lv j nw wp X0 R X →
      R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩) :
    ∀ k R X, LLB env ret top regs m fp N0 lv j nw wp X0 k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩ := by
  refine Total.loop (I := rvIsa) (LLB env ret top regs m fp N0 lv j nw wp X0) fun k R M hLB ih => ?_
  obtain ⟨hL, hRB, hg, hVF, hRW, hGL⟩ := hLB
  have hL0 := PLift.up hL
  obtain ⟨h2, h9, h18, h27, h26, h22, h12, h23, h10, h25, h15, h14, hk1, hkn, hrw, hra, hjw, hjg, hD, hI, h63, hV,
    hcap, hlen, hfr⟩ := hL
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hrl := hrw.lt
  have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
    have := hW.nextAddr_ge; unfold InWin at hrw; omega
  have hn0' : (R .x23).toNat ≠ 0 := by omega
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hcap] at hb
  obtain ⟨hp0, hbl, hpa⟩ := hb.resolve_left hn0'
  unfold Env.Live at hbl
  have hpw : InWin env (vecPtr M (top + 18446744073709551400#64)) (16 * (R .x23).toNat) :=
    .inl ⟨hp0, by omega⟩
  have hfr' : (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat := by
    rcases hfr with h | h
    · rw [hcap] at h; exact absurd (by rw [h]; rfl) hn0'
    · exact h
  have es : (R .x15).toNat = (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat + 8 * (k - 1) := by omega
  have ed : (R .x14 + 18446744073709551608#64).toNat =
      (vecPtr M (top + 18446744073709551400#64)).toNat + 16 * ((R .x23).toNat - k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have Ls := (hrw.sub (x := R .x15) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld := (hpw.sub (x := R .x14 + 18446744073709551608#64) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld8 := (hpw.sub (x := R .x14) (w := 8) (by omega) (by omega)).inWindow hW
  have hR := And.intro h2 (And.intro h25 h12)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen (And.intro hfr (And.intro hRB
    (And.intro hg (And.intro hVF (And.intro hRW hGL))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr hRB hg hVF hRW hGL
  rv_symT hp stop [944, 956] with [hlim]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL⟩ := hX.down
    gen_mem
    obtain ⟨LM', ep⟩ := VerifyWhirT.cl_step hL0.down hO0 hlim hXe.symm
    have hnx : env.next X = env.next M := by
      rw [← hXe, Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
    have R' := rb_it hRB hD hI LM'.2.2.2.1 (by rw [hnx]) (by rw [hnx])
    have gr : Ground X (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [← hXe, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hg
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (by
      rw [show R .x15 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) from BitVec.eq_of_toNat_eq (by omega)])
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, h9, h18, h27, h26, h22, rfl, h23, h10, rfl, ?_, ?_, ?_, ?_, hrw, hra,
      LM'⟩, R', gr, hVF, hRW, glen_it hGL hI LM'.2.2.2.1⟩
    all_goals try simp only [Tactic.rf]
    · exact VerifyWhirT.x15_step h15 (by omega) hk2
    · rw [ep]; exact VerifyWhirT.x14_step h14 (by omega) hk1
    · omega
    · omega
  · exact hfin _ _ ⟨⟨rfl, h9, h18, h27, h26, h22, rfl, h10, LM'⟩, R', gr, hVF, hRW,
      glen_it hGL hI LM'.2.2.2.1⟩ h23

set_option rv_sym.heap true in
/-- **Past the copy loop** (steps 478 to 494) at level `0`: the header moved to `sp + 0x228`, of the row's
    `W = 2^F` words. -/
theorem ex_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState} (hlv0 : lv = 0)
    (hok : ∀ R X, A5B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, LEB env ret top regs m fp N0 lv j nw wp X0 R X →
      R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h9, h18, h27, h26, h22, h12, h10, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, hRB, hg, hVF,
    hRW, hGL⟩ h23
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hW0 := hRW.2 j hjw
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h12 h10)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro hV (And.intro hcap (And.intro hfr (And.intro hRB (And.intro hg (And.intro hVF
    (And.intro hRW (And.intro hGL h23)))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 hV hcap hfr hRB hg hVF hRW hGL h23
  rv_symT hp stop [990] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, hV, hcap, hfr, hRB, hg, hVF, hRW, hGL, h23⟩ := hX.down
  gen_mem
  obtain ⟨I4, V4, F4⟩ := VerifyWhirT.hdr_copy hI hO0 hlim hW.top_le h16 hV hfr (l := R .x23) (by rw [hcap]) rfl rfl
    hXe.symm
  have hnx : env.next X = env.next M := by
    rw [← hXe]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  have R4 := rb_it hRB hD hI I4 (by rw [hnx]) (by rw [hnx])
  have gr : Ground X (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [← hXe]
    simp (disch := first | decide | assumption) only [get_slot_hi]
    exact hg
  have hl : (vecLen X (top + 18446744073709551464#64)).toNat = 2 ^ FOf (LOf regs) lv := by
    obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 X
    simp only [BitVec.reduceAdd] at lX
    rw [lX, ← hXe]
    rd
    rw [h23, hW0, hlv0]
    rfl
  exact hok _ _ ⟨⟨rfl, rfl, h9, h18, h27, h26, h22, rfl, hjw, hjg, hD, I4, V4, F4⟩, ⟨R4, gr, hVF, hRW,
    glen_it hGL hI I4⟩, hl⟩

end Rv64mc.Proof.Whir.VerifyWhirB
