/-
  Rv64mc.Proof.Whir.VerifyWhirB.Level

  A level's start in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template steps 51 to 108,
  `VerifyWhirT.lvl_ok`'s): the fold `F = folds[lv]` is `foldsOf log_n`'s (`XB`'s folds), `4` or `6`, so `32 F` fits
  an `isize` (no `handle_error`), `F ≠ 0` (no level without rounds), and `alloc(32 F)` takes the rounds' block of the
  budget (`roundsN`). The rounds' buffer lies above `N0`, the level's frame words give `XL`, and the round loop's head
  is reached with `RInvB` at no round.

  ## Main definitions

  * `AlW`

  ## Main results

  * `folds_le`, `fold_words`, `lvl_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Entry

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM VInv RInv LvM RdW base_slot tr_frame base_call fr_store spill_ok idx8
  shl3 rinv_of)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `alloc` with no abort and its heap use (`BoolB1a.allocW`'s form). -/
def AlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- Every fold is `4` or `6`. -/
theorem folds_le (L j : Nat) (hj : j < (foldsOf L).length) : 4 ≤ FOf L j ∧ FOf L j ≤ 6 := by
  unfold FOf foldsOf at *
  rcases j with _ | j
  · simp
  · simp only [List.length_cons, List.length_replicate] at hj
    simp [List.getD_eq_getElem?_getD, show j < (L - 12) / 4 + 1 by omega]

/-- **The fold's word** passes the code's checks: `32 F` within `isize::MAX` rounded down to 8 (no `handle_error`),
    `32 F ≠ 0`, `F ≠ 0`, and `32 F` as a number. -/
theorem fold_words {F : Nat} (h4 : 4 ≤ F) (h6 : F ≤ 6) :
    (BinOp.ult.eval (0#64) (BitVec.ofNat 64 F >>> 59) |||
        BinOp.ult.eval (9223372036854775800#64) (BitVec.ofNat 64 F <<< 5) = 0#64) ∧
      BitVec.ofNat 64 F <<< 5 ≠ 0#64 ∧ BitVec.ofNat 64 F ≠ 0#64 ∧ (BitVec.ofNat 64 F <<< 5).toNat = 32 * F ∧
      (BitVec.ofNat 64 F).toNat = F := by
  interval_cases F <;> decide

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self])

set_option hygiene false in
/-- A word of the frame at or above the stack pointer. -/
local macro "tl" : tactic =>
  `(tactic| exact Tactic.le_of_toNat
    (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

-- `VerifyWhirT.lvl_ok`'s run with `XB`'s budget, folds and headers carried through the spills.
set_option maxHeartbeats 460000 in
set_option rv_sym.heap true in
/-- **A level's start with no abort** (step 51): to the round loop's head with no round done. -/
theorem lvl_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hrl : ∀ R M, RInvB env ret top regs m fp N0 lv 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hV, h6, h12L, hg, h27, hXB, h20, hGL⟩
  obtain ⟨h2, h21, h19, h18, h26, h11, hlv, h12, hw6, ha6, hw25, ha25, hq, hB, h8, hvA, hlA, hpA, hG, hfA, hfG, hAG⟩ :=
    hV
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨-, ld6, al6⟩ := idx8 hw6 ha6 hlv hW
  obtain ⟨-, ld25, al25⟩ := idx8 hw25 ha25 hlv hW
  have hlvL : lv < (foldsOf (LOf regs)).length := by omega
  have hFv : M.getMem (R .x6 + BitVec.ofNat 64 lv <<< 3) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
    rw [shl3 hw6 hlv, h6]; exact xb_folds hXB lv hlvL
  have hF46 := folds_le (LOf regs) lv hlvL
  have hR := And.intro h2 (And.intro h21 (And.intro h19 (And.intro h18 (And.intro h26 (And.intro h11 h20)))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro hvA (And.intro hlA (And.intro hpA (And.intro hG
    (And.intro hfA (And.intro hfG (And.intro hAG (And.intro hq (And.intro hXB (And.intro hg h27))))))))))))
  clear hB h8 hvA hlA hpA hG hfA hfG hAG hq hXB hg h27
  rv_symT hp stop [260, 482] with [hL, hlim, al6, al25] using [hal, hhe]
  all_goals try (first | exact ld6 | exact ld25)
  all_goals
    obtain ⟨hB, h8, hvA, hlA, hpA, hG, hfA, hfG, hAG, hq, hXB, hg, h27⟩ := hX.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    obtain ⟨c1, c2, c3, c4, c5⟩ := fold_words hF46.1 hF46.2
    rw [← hFv] at c1 c2 c3 c4 c5
  -- `32 F` too large: `handle_error`
  · intro _ _ _ _ _ _; exact absurd c1 hc
  -- no fold
  · exact absurd hc c3
  -- `32 F = 0`
  · exact absurd hc_2 c2
  · rw [c4]; omega
  · have hb := xb_fit hXB
    rw [remN_split hlvL (by rw [qs_len hq]; exact hlvL)] at hb
    unfold roundsN at hb
    unfold Runtime.AllocB.allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [c4]
    simp only [show FOf (LOf regs) lv ≠ 0 by omega, ↓reduceIte] at hb
    generalize FOf (LOf regs) lv * (nsN 4 + gaN (LOf regs)) = P at hb
    omega
  -- `alloc` returned null: `handle_error`
  · intro _ _ _ _ _ _; exfalso; have := hret2_16; rw [hc] at this; simp at this; omega
  -- no fold
  · exact absurd hc c3
  -- the rounds' block, the spills, the round loop's head
  · have hF1 : env.Frame top Tactic.F M _ := Env.Frame.trans (by
      repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn) hret2_14 (by tn) (fun _ h => False.elim h)
    have hT := tr_frame (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hO0 (by tn) (by omega) hret2_14 (fun _ h => False.elim h)
    obtain ⟨b2, -⟩ := base_call (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hlim htr hro hret2_14 hret2_20 hret2_15 (fun _ h => False.elim h) (fun a h _ => keep2_1 a h)
      hT.1 hT.2
    have hq1 := hret2_14.1
    have hbud := hret2_19
    unfold Runtime.AllocB.allocBudget at hbud
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hbud
    rw [c4] at hbud
    have h704 : 704 ≤ top.toNat := by omega
    gen_mem
    have hFX : env.Frame top Tactic.F M X := by
      rw [← hXe]
      repeat' (first | exact hF1 | refine fr_store ?_ ?_ ?_)
      all_goals tn
    have hnX : env.next X = env.next m2 := by
      rw [← hXe]
      repeat rw [Env.next_setMem_stack (by tn)]
    refine hrl _ _ ⟨rinv_of (spill_ok b2 hO0 hlim hnx htop h16 hF1 hn0 hvA hpA hG hfA hfG hAG ?_ h8 ?_ ?_ ?_ ?_
      (.inr ⟨by omega, by unfold Env.Live; omega, hret2_17⟩) (by omega) rfl (.inr hret2_16) hlv h12 hw6 ha6 hw25 ha25 hq
      (shl3 hw6 hlv) hXe.symm) rfl h8 rfl hlA rfl rfl hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      refine (keep2_1 _ ?_).trans ?_
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tl
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd
    iterate 4 exact (keep2_1 _ (by tl)).trans (by rd)
    · obtain ⟨-, -, cX, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
      simp only [BitVec.reduceAdd] at pX
      refine xl_of ?_ ?_ hlvL ?_ ?_ rfl ?_
      · rw [← hXe]; rd; rw [keep2_1 _ (by tl)]; rd; exact h6
      · rw [← hXe]; rd; exact h12L
      · rw [cX, ← hXe]; rd; exact c5
      · unfold FreshN; right; rw [pX, ← hXe]; rd; have := (xb_n0 hXB).2; omega
      · rw [← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
    · unfold Ground
      rw [← hXe]
      simp (disch := first | decide | assumption) only [get_slot_hi]
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn))]
      simp (disch := first | decide | assumption) only [get_slot_hi]
      exact hg
    · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
      obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      simp only [BitVec.reduceAdd] at lX lM
      rw [lX, ← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
      rw [← lM, hlA, h27, Nat.add_zero]
    · have hb := xb_fit hXB
      refine xb_frame hXB hG.1 hFX (fun _ h => h.elim) ?_ (by rw [h27]; omega) fun c hc => ?_
      · rw [hnX, h27, remN_split hlvL (by rw [qs_len hq]; exact hlvL)]
        unfold roundsN rcN
        simp only [show FOf (LOf regs) lv ≠ 0 by omega, ↓reduceIte, Nat.sub_zero]
        generalize FOf (LOf regs) lv * (nsN 4 + gaN (LOf regs)) = P
        omega
      · rw [← hXe]
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (rd; rw [keep2_1 _ (by tl)]; rd)
    · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
      obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
      simp only [BitVec.reduceAdd] at lX lM
      unfold GLen at hGL ⊢
      rw [lX, ← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
      rw [← lM]; exact hGL

end Rv64mc.Proof.Whir.VerifyWhirB
